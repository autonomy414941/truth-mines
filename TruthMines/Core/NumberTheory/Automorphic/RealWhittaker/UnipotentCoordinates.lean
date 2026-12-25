/- SPDX-License-Identifier: MIT -/
module

/- The shared real matrix algebra comes from Truth Mines commit
   71d869b0502fca73dc63a928e20e9e1183920103 (real Whittaker work). -/

public import TruthMines.Core.LinearAlgebra.Unitriangular.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels

/-! Real entry coordinates on the native long-cell unipotent group. -/

@[expose] public section
noncomputable section

open Matrix
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker

namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

/-- The matrix-valued homomorphism of the existing coordinate group. -/
def toMatrixHom {R : Type*} [CommRing R] :
    Unitriangular n R →* Matrix (Fin n) (Fin n) R where
  toFun := Unitriangular.toMatrix
  map_one' := Unitriangular.toMatrix_one
  map_mul' := Unitriangular.toMatrix_mul

/-- Matches the existing unitriangular coordinate group with the actual
longest-Weyl unipotent subgroup; the underlying matrix is unchanged. -/
def longestUnipotentEquiv (n:ℕ)(F:Type*) [Field F] :
    Unitriangular n F ≃* inversionUnipotent F (Fin.revPerm (n:=n)) where
  toFun u := ⟨(toMatrixHom (n:=n) (R:=F)).toHomUnits u,by
    rw [Exhaustion.longestInversion_eq_upperUnipotent,Gn.mem_N]
    intro i j hij
    change u i j = _
    rcases hij.lt_or_eq with h|h
    · rw [u.below_diag_zero h,Matrix.one_apply_ne h.ne']
    · subst j;rw [u.diag_one,Matrix.one_apply_eq]⟩
  invFun v := {
    toMatrix:=v.val.val
    diag_one:=(mem_inversionUnipotent_iff _ _).mp v.2 |>.2.1
    below_diag_zero:=fun {i j} h=>((mem_inversionUnipotent_iff _ _).mp v.2).1 i j h }
  left_inv _ := Unitriangular.toMatrix_injective rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' u v := Subtype.ext (map_mul (toMatrixHom (n:=n) (R:=F)).toHomUnits u v)

abbrev UpperCoordinates (n:ℕ) := Unitriangular.UpperIndex n → ℝ

/-- Product real coordinates on the genuine group, not independent formal
Whittaker parameters. -/
def rootChart (n:ℕ) :
    UpperCoordinates n ≃ inversionUnipotent ℝ (Fin.revPerm (n:=n)) :=
  Unitriangular.upperEquiv.symm.trans (longestUnipotentEquiv n ℝ).toEquiv

@[simp] theorem rootChart_apply_entry (x:UpperCoordinates n)(p:Unitriangular.UpperIndex n):
    (rootChart n x).val.val p.val.1 p.val.2=x p :=
  Unitriangular.ofUpper_apply x p.2

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
