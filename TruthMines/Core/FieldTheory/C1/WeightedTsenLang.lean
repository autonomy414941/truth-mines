/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.WeightedExtensions

/-! The weighted Tsen--Lang theorem for all finite-transcendence-degree
extensions of a field with the weighted homogeneous-system property.
In particular, algebraically closed constants and finite constants
give the stated full system inequalities. -/

@[expose] public noncomputable section

namespace TruthMines.Core.FieldTheory.C1

universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

/-- Weighted homogeneous-system property under arbitrary extensions
of finite transcendence degree, using the actual field tower. -/
theorem HasWeightedCi.of_trdeg {i r : ℕ} (hK : HasWeightedCi K i)
    (htr : Algebra.trdeg K F = r) : HasWeightedCi F (i+r) :=
  property_of_trdeg HasWeightedCi (fun h e => h.of_ringEquiv e) (fun h => h.ratFunc)
    (fun h => h.algebraicExtension) hK htr

/-- Tsen--Lang for systems of potentially different positive
degrees over an arbitrary finite-transcendence-degree extension of
an algebraically closed field. The bound is sum_j d_j^r < n. -/
theorem hasWeightedCi_of_isAlgClosed_trdeg [IsAlgClosed K] {r : ℕ}
    (htr : Algebra.trdeg K F = r) : HasWeightedCi F r := by
  simpa using (hasWeightedCi_zero_of_isAlgClosed (K := K)).of_trdeg htr

/-- The finite-ground-field version has exponent r+1. -/
theorem hasWeightedCi_of_finite_trdeg [Finite K] {r : ℕ}
    (htr : Algebra.trdeg K F = r) : HasWeightedCi F (r+1) := by
  simpa [Nat.add_comm] using (hasWeightedCi_one_of_finite (K := K)).of_trdeg htr

end TruthMines.Core.FieldTheory.C1
