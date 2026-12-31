module

public import TruthMines.Results.GeometricFractions.Statement
public import TruthMines.Results.GeometricFractions.Main

/-!
# A concrete family at the powers of two

For each i = 0,1,2,… put i+2 at every power of two and 1 elsewhere.
The digit at position zero is 1.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open TruthMines.Core.NumberTheory.Transcendence TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

theorem dyadic_gap (n : ℕ) : gap dyadic n = 2 ^ n := by
  rw [gap,dyadic,dyadic,pow_succ]
  omega

theorem dyadic_geometric : Geometric dyadic := by
  refine ⟨strictMono_nat_of_lt_succ (fun n => ?_),2,fun n => ⟨2,le_rfl,le_rfl,?_⟩⟩
  · exact tsub_pos_iff_lt.mp (show 0 < gap dyadic n by rw [dyadic_gap]; positivity)
  · rw [dyadic_gap,dyadic_gap,pow_succ]

private theorem grid_digit (i n : ℕ) : powerDigits i (dyadic n) = (i : ℤ)+2 := by
  simp [powerDigits]

theorem power_sparse (i : ℕ) : Sparse dyadic 1 (powerDigits i) := by
  refine ⟨⟨i+2,fun k => ?_⟩,fun k hk => by simp [powerDigits,hk]⟩
  unfold powerDigits
  split <;> omega

theorem power_separated : Separated dyadic 1 powerDigits := by
  constructor
  · intro i
    exact ⟨0,fun n => ⟨0,le_rfl,by simp only [grid_digit]; omega⟩⟩
  · intro i j h
    exact ⟨0,fun n => ⟨0,le_rfl,by simp only [grid_digit]; omega⟩⟩

/-- All the values at once, with a choice of product field. -/
theorem powers {K : IntermediateField qbar ℂ} (hK : ProductField K) :
    AlgebraicIndependent K.acl (fun i : ℕ => (value (powerDigits i) : ℂ)) :=
  over hK le_rfl dyadic_geometric power_sparse (fun n i => by rw [grid_digit]; omega)
    power_separated

end TruthMines.GeometricFractions
