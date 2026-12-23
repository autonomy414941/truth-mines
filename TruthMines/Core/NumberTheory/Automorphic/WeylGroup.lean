/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The integral Weyl representatives of general linear groups

The permutation acts on basis vectors by the Weyl permutation itself. Thus the row convention
for Mathlib's underlying permutation matrix uses the inverse permutation. The same representatives
are used for minuscule double cosets and standard intertwining integrals.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix

variable {n : ℕ}

/-- The standard Weyl representatives act on basis vectors by the given permutation. -/
def weylRepresentative (R : Type*) [Ring R] :
    Equiv.Perm (Fin n) →* GeneralLinearGroup (Fin n) R :=
  (Matrix.permMatrixHom (R := R)).toHomUnits

theorem weylRepresentative_val (R : Type*) [Ring R] (w : Equiv.Perm (Fin n)) :
    (weylRepresentative R w).val = w⁻¹.permMatrix R := rfl

theorem map_weylRepresentative {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.map f (weylRepresentative R w) = weylRepresentative S w := by
  apply Units.ext
  change (w⁻¹.permMatrix R).map f = w⁻¹.permMatrix S
  ext i j
  simp only [Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  split <;> simp_all

/-- Conjugation by the Weyl representative simultaneously permutes both matrix indices. -/
theorem weylRepresentative_conj_apply {R : Type*} [Ring R]
    (w : Equiv.Perm (Fin n)) (g : GeneralLinearGroup (Fin n) R) (a b : Fin n) :
    (weylRepresentative R w * g * (weylRepresentative R w)⁻¹).val a b =
      g.val (w.symm a) (w.symm b) := by
  have hw : ((weylRepresentative R w)⁻¹).val = w.permMatrix R := by
    rw [← map_inv, weylRepresentative_val, inv_inv]
  change ((weylRepresentative R w).val * g.val * ((weylRepresentative R w)⁻¹).val) a b = _
  rw [weylRepresentative_val, hw, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem weylRepresentative_mem_integralSubgroup {F : Type*} [Field F]
    (O : Subring F) (w : Equiv.Perm (Fin n)) :
    weylRepresentative F w ∈ integralSubgroup n O :=
  ⟨weylRepresentative O w, map_weylRepresentative O.subtype w⟩

open TruthMines.Core.NumberTheory.Arith

theorem weylRepresentative_mem_finitePlaceIntegralSubgroup
    {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (w : Equiv.Perm (Fin n)) :
    weylRepresentative (Place.fin v).Completion w ∈ finitePlaceIntegralSubgroup n v :=
  weylRepresentative_mem_integralSubgroup (Place.fin v).subring w

end TruthMines.Core.NumberTheory.Automorphic
