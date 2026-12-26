module

public import TruthMines.Results.AlphabetReduction.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Information budget for one inspected subsystem with an arbitrary untouched reference. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]

/-- Insert a one-dimensional middle register in strong subadditivity. -/
private theorem subadd (ρ : DensityMatrix (Q × R)) :
    ρ.vonNeumannEntropy ≤
    ρ.marginalLeft.vonNeumannEntropy + ρ.marginalRight.vonNeumannEntropy := by
  let e : (Q × Unit) × R ≃ Q × R := Equiv.prodCongr (Equiv.prodUnique Q Unit) (Equiv.refl R)
  let f : Unit × R ≃ R := Equiv.uniqueProd R Unit
  let τ := ρ.reindex e
  have hl : τ.marginalLeft = ρ.marginalLeft.reindex (Equiv.prodUnique Q Unit) := by
    apply DensityMatrix.ext
    rfl
  have hr : (τ.reindex (Equiv.prodAssoc Q Unit R).symm).marginalRight =
      ρ.marginalRight.reindex f := by
    apply DensityMatrix.ext
    rfl
  have h := τ.vonNeumannEntropy_strongSubadditivity
  have k := (le_add_of_nonneg_right τ.marginalLeft.marginalRight.vonNeumannEntropy_nonneg).trans h
  rwa [hl, hr, DensityMatrix.vonNeumannEntropy_reindex,
    DensityMatrix.vonNeumannEntropy_reindex, DensityMatrix.vonNeumannEntropy_reindex] at k

/-- Insert a one-dimensional first register in weak monotonicity. -/
private theorem triangle (ρ : DensityMatrix (Q × R)) :
    ρ.marginalRight.vonNeumannEntropy ≤
    ρ.marginalLeft.vonNeumannEntropy + ρ.vonNeumannEntropy := by
  let e : (Unit × Q) × R ≃ Q × R := Equiv.prodCongr (Equiv.uniqueProd Q Unit) (Equiv.refl R)
  let τ := ρ.reindex e
  have hl : τ.marginalLeft = ρ.marginalLeft.reindex (Equiv.uniqueProd Q Unit) := by
    apply DensityMatrix.ext
    rfl
  have hc : τ.marginalRight = ρ.marginalRight := by
    apply DensityMatrix.ext
    ext i j
    change (∑ u : Unit × Q, ρ.mat (u.2,i) (u.2,j)) = ∑ q : Q, ρ.mat (q,i) (q,j)
    rw [Fintype.sum_prod_type]
    simp
  have hr : (τ.reindex (Equiv.prodAssoc Unit Q R).symm).marginalRight = ρ := by
    apply DensityMatrix.ext
    ext i j
    change (∑ _ : Unit, ρ.mat i j) = ρ.mat i j
    simp
  have h := τ.vonNeumannEntropy_weakMonotonicity
  have k := (le_add_of_nonneg_left τ.marginalLeft.marginalLeft.vonNeumannEntropy_nonneg).trans h
  rwa [hl, hc, hr, DensityMatrix.vonNeumannEntropy_reindex] at k

/-- Only the dimension of Q is charged even with an entangled reference. -/
theorem budget [Nonempty Q] (ρ σ : DensityMatrix (Q × R))
    (h : ρ.marginalRight = σ.marginalRight) :
    ρ.vonNeumannEntropy - σ.vonNeumannEntropy ≤ 2 * Real.log (Fintype.card Q) := by
  have u := subadd ρ
  rw [h] at u
  linarith only [u, triangle σ, ρ.marginalLeft.vonNeumannEntropy_le_log_card,
    σ.marginalLeft.vonNeumannEntropy_le_log_card]

end TruthMines.Results.AlphabetReduction
