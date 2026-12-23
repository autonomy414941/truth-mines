import EqualRankWeightedCellScratch

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open NumberField Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators ENNReal

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Wt" => (Fin (n + 1) → ℤ)
private abbrev chamberSubtype (rank : ℕ) :=
  Subtype (fun ell : Fin (rank + 1) → ℤ => Antitone ell ∧ ∀ i, 0 ≤ ell i)

local notation "Ch" => chamberSubtype n
local notation "bb[" ell "]" => diagonalInBorel (fun i => v.uniformizer ^ ell i)
local notation "gg[" ell "]" => Subtype.val (bb[ell])
local notation "mm[" ell "]" => (borelHalfModulus v (n + 1) (bb[ell]) : ℂ)
local notation "rr[" ell "]" => (ENNReal.ofReal (‖mm[ell]‖ ^ 2))⁻¹

/-- The exact complex cell sum after removing the zero chambers and
cancelling the two equal-rank half-moduli. -/
theorem equalRank_weightedDiagonalSum_of_values
    (A B : Gv → ℂ) (t : ℂ) (x y : Wt → ℂ)
    (hdom : ∀ ell : Wt, ¬ Antitone ell → A (gg[ell]) = 0)
    (hA : ∀ ell : Ch, A (gg[ell.val]) = mm[ell.val] * x ell.val)
    (hB : ∀ ell : Ch, B (gg[ell.val]) = mm[ell.val] * y ell.val)
    (hdet : ∀ ell : Wt, v.ord (Gn.det (gg[ell])) = ∑ i, ell i) :
    (∑' ell : Wt, (ENNReal.toReal (rr[ell])) • equalRankGroupTest v n A B t (gg[ell])) =
      ∑' ell : Ch, x ell.val * y ell.val * t ^ (∑ i, ell.val i) := by
  calc
    _ = ∑' ell : Ch,
        (ENNReal.toReal (rr[ell.val])) • equalRankGroupTest v n A B t (gg[ell.val]) :=
      equalRank_tsum_nonnegativeChamber v n A B t hdom
        (fun ell z => (ENNReal.toReal (rr[ell])) • z) (fun _ => smul_zero _)
    _ = _ := by
      apply tsum_congr
      intro ell
      simpa only [ite_eq_left (ell.property.2 (Fin.last n))] using
        equalRank_weightedCell_of_values v n ell.val A B t (x ell.val) (y ell.val)
          (hA ell) (hB ell) (hdet ell.val)

/-- The chamber absolute sum is finite once the genuine same-rank
coefficient sequence is absolutely summable. In particular no
cancellation is used to justify the quotient Bochner integral. -/
theorem equalRank_absoluteDiagonalSum_lt_top_of_values
    (A B : Gv → ℂ) (t : ℂ) (x y : Wt → ℂ)
    (hdom : ∀ ell : Wt, ¬ Antitone ell → A (gg[ell]) = 0)
    (hA : ∀ ell : Ch, A (gg[ell.val]) = mm[ell.val] * x ell.val)
    (hB : ∀ ell : Ch, B (gg[ell.val]) = mm[ell.val] * y ell.val)
    (hdet : ∀ ell : Wt, v.ord (Gn.det (gg[ell])) = ∑ i, ell i)
    (hS : Summable fun ell : Ch => ‖x ell.val * y ell.val * t ^ (∑ i, ell.val i)‖) :
    (∑' ell : Wt, rr[ell] * ENNReal.ofReal ‖equalRankGroupTest v n A B t (gg[ell])‖) < ⊤ := by
  calc
    _ = ∑' ell : Ch,
        rr[ell.val] * ENNReal.ofReal ‖equalRankGroupTest v n A B t (gg[ell.val])‖ :=
      equalRank_tsum_nonnegativeChamber v n A B t hdom
        (fun ell z => rr[ell] * ENNReal.ofReal ‖z‖) (by intro ell; simp)
    _ = ∑' ell : Ch, ENNReal.ofReal ‖x ell.val * y ell.val * t ^ (∑ i, ell.val i)‖ := by
      apply tsum_congr
      intro ell
      simpa only [ite_eq_left (ell.property.2 (Fin.last n))] using
        equalRank_absoluteCell_of_values v n ell.val A B t (x ell.val) (y ell.val)
          (hA ell) (hB ell) (hdet ell.val)
    _ < ⊤ := hS.tsum_ofReal_lt_top

#print axioms equalRank_weightedDiagonalSum_of_values
#print axioms equalRank_absoluteDiagonalSum_lt_top_of_values

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
