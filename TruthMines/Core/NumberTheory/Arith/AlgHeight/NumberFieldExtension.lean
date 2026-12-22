module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Basic
import Mathlib.Tactic.Ring

/-!
# Relative logarithmic height under scalar extension

The existing height of an algebraic number is invariant under embeddings.
Clearing its degree denominators gives the extension law for Mathlib's
relative logarithmic height used by the elliptic pairing.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Arith

/-- The relative logarithmic height scales by the degree of a number-field extension. -/
theorem logHeight₁_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    Height.logHeight₁ (algebraMap K L x) =
      (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  let _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have h := height_map (algebraMap K L) x
  rw [height_eq, height_eq] at h
  have hk : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hl : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have hd : (Module.finrank ℚ L : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  apply (mul_right_cancel₀ hk)
  calc
    Height.logHeight₁ (algebraMap K L x) * (Module.finrank ℚ K : ℝ) =
        Height.logHeight₁ x * (Module.finrank ℚ L : ℝ) := (div_eq_div_iff hl hk).mp h
    _ = ((Module.finrank K L : ℝ) * Height.logHeight₁ x) *
        (Module.finrank ℚ K : ℝ) := by rw [hd]; ring

end TruthMines.Core.NumberTheory.Arith
