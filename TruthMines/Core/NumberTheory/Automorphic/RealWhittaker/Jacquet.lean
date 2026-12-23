module
public import TruthMines.Core.LinearAlgebra.Unitriangular.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GramIwasawa
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The Jacquet integral of the real spherical vector
The integral lives on the genuine upper unipotent subgroup of the real matrix
group, in strict upper-entry coordinates with product Lebesgue measure.
The Bochner integral is total; absolute convergence is a separate assertion.
-/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators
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

/-- Standard real generic character with value exp(2πit) on every simple root. -/
def realGenericCharacter (n:ℕ) :
    inversionUnipotent ℝ (Fin.revPerm (n:=n)) →* Circle where
  toFun u:=Real.fourierChar (StandardCharacter.simpleRootSum u)
  map_one' := by rw [StandardCharacter.simpleRootSum_one,AddChar.map_zero_eq_one]
  map_mul' u v := by rw [StandardCharacter.simpleRootSum_mul,AddChar.map_add_eq_mul]

theorem realGenericCharacter_root {i j:Fin n}
    (h:IsSimpleRoot i j)(t:ℝ):
    realGenericCharacter n (Genericity.upperUnipotentRoot h.lt t)=Real.fourierChar t:=by
  change Real.fourierChar (StandardCharacter.simpleRootSum _)=_
  rw [StandardCharacter.simpleRootSum_root h]

def jacquetIntegrand (a:Fin n→ℂ)(g:Gn n ℝ)(x:UpperCoordinates n):ℂ :=
  sphericalVector a (Gn.w0 n ℝ * (rootChart n x).val * g) *
  ((realGenericCharacter n (rootChart n x))⁻¹:Circle)

def sphericalJacquet (a:Fin n→ℂ)(g:Gn n ℝ):ℂ :=
  ∫x:UpperCoordinates n,jacquetIntegrand a g x

/-- Class-one Whittaker normalization of Ishii and Stade, equation (1.5). -/
def sphericalWhittaker (a:Fin n→ℂ)(g:Gn n ℝ):ℂ :=
  (∏p:Unitriangular.UpperIndex n,Complex.Gammaℝ (1+a p.val.1-a p.val.2))*sphericalJacquet a g

theorem sphericalJacquet_right_orthogonal (a:Fin n→ℂ)(g k:Gn n ℝ)
    (hk:(k:Matrix (Fin n) (Fin n) ℝ)∈Matrix.orthogonalGroup (Fin n) ℝ):
    sphericalJacquet a (g*k)=sphericalJacquet a g:=by
  unfold sphericalJacquet
  apply integral_congr_ae
  filter_upwards with x
  unfold jacquetIntegrand
  rw [←mul_assoc (Gn.w0 n ℝ * (rootChart n x).val) g k,
    sphericalVector_right_orthogonal _ _ _ hk]

theorem sphericalWhittaker_right_orthogonal (a:Fin n→ℂ)(g k:Gn n ℝ)
    (hk:(k:Matrix (Fin n) (Fin n) ℝ)∈Matrix.orthogonalGroup (Fin n) ℝ):
    sphericalWhittaker a (g*k)=sphericalWhittaker a g:=by
  unfold sphericalWhittaker
  rw [sphericalJacquet_right_orthogonal _ _ _ hk]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end

#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.sphericalJacquet_right_orthogonal
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.realGenericCharacter_root
