/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Adapted from cslib-community/cslib-frontier, revision
7c25159ebb6c524deab1ccb0128ec99b9b4c1baf.
Released under the Apache License 2.0; see TruthMines/Core/LICENSE-APACHE.
This port retains only the constructions needed for rational cyclic norm descent,
with imports, namespace, and compatibility changes for the current Core.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Cauchy–Binet over a commutative ring

The exterior-power proof is used for the determinantal-divisor uniqueness
of the ordered Smith form.
-/

@[expose] public section

set_option autoImplicit false

open Set.powersetCard exteriorPower Module

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι] {n : ℕ}

/-- **The Cauchy–Binet formula.** The determinant of the product of an `n × ι` matrix and an
`ι × n` matrix is the sum, over the `n`-element subsets `s` of `ι`, of the products of the
`n × n` minors on the columns `s` of `A` and the rows `s` of `B`. -/
theorem det_mul_eq_sum_powersetCard (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R) :
    (A * B).det = ∑ s : Set.powersetCard ι n,
      (A.submatrix id (ofFinEmbEquiv.symm s)).det *
        (B.submatrix (ofFinEmbEquiv.symm s) id).det := by
  classical
  set b := Pi.basisFun R ι
  set f : Fin n → Dual R (ι → R) := fun j => ∑ k, B k j • LinearMap.proj k
  have hAB : (A * B).det =
      pairingDual R (ι → R) n (ιMulti R n f) (ιMulti R n fun i => A i) := by
    rw [pairingDual_ιMulti_ιMulti]
    congr 1
    ext i j
    simp [f, Matrix.mul_apply, mul_comm]
  rw [hAB, ← (b.exteriorPower n).sum_repr (ιMulti R n fun i => A i), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, basis_repr_apply, ιMultiDual_apply_ιMulti, basis_apply, ιMulti_family,
    pairingDual_ιMulti_ιMulti, smul_eq_mul]
  congr 2
  ext i j
  simp [f, b, LinearMap.sum_apply, Pi.single_apply]


end Matrix
