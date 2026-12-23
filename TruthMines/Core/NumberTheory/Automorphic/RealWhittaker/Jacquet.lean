module
public import TruthMines.Core.LinearAlgebra.Unitriangular.Determinant
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.SphericalVector
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.UnipotentCoordinates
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

theorem rootChart_det (x:UpperCoordinates n):(rootChart n x).val.val.det=1:=
  (Unitriangular.ofUpper x).det_toMatrix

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

/-- Real gamma factors attached to the positive roots. -/
def jacquetGamma (a:Fin n→ℂ):ℂ:=
  ∏q:Unitriangular.UpperIndex n,Complex.Gammaℝ (1+a q.val.1-a q.val.2)

/-- Class-one Whittaker normalization of Ishii and Stade, equation (1.5). -/
def sphericalWhittaker (a:Fin n→ℂ)(g:Gn n ℝ):ℂ :=
  jacquetGamma a*sphericalJacquet a g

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
