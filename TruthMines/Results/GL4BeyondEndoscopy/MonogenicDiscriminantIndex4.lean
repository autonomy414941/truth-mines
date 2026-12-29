-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicGlobalIndex4
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # Discriminant and the actual monogenic global index -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module NumberField Matrix
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀

/-- The discriminant of the actual rational power basis differs
from the field discriminant by the square of the actual integer
index, already identified with the product of local colengths. -/
theorem monogenicMappedBasis4_discr (hP : P.Monic) :
    Algebra.discr ℚ (monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP) =
      (globalYunIndex4 P hP : ℚ)^2 * (NumberField.discr E₀ : ℚ) := by
  let c := monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP
  let b₀ := NumberField.integralBasis E₀
  let e := b₀.indexEquiv c
  let b := b₀.reindex e
  let B := (RingOfIntegers.basis E₀).reindex e
  let R := (monogenicIntoRingOfIntegers4 P hP).range.toAddSubgroup
  let f := (monogenicIntoRingOfIntegers4 P hP).toAddMonoidHom.toIntLinearMap
  let ef : AdjoinRoot P ≃ₗ[ℤ] R :=
    LinearEquiv.ofInjective f (monogenicIntoRingOfIntegers4_injective P hP)
  let C := (AdjoinRoot.powerBasisAux' hP).map ef
  let t : Fin P.natDegree → A := fun j => (C j).val
  let M : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ := B.toMatrix t
  have hindex : R.index=M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det B R C,Basis.det_apply]
  have hglobal : M.det.natAbs=globalYunIndex4 P hP :=
    hindex.symm.trans (monogenicGlobalIndex4_eq P hP)
  have htc (j : Fin P.natDegree) : algebraMap A E₀ (t j) = c j :=
    monogenicBaseMap4_basis (algebraMap ℤ ℚ) P hP j
  have hm : b.toMatrix c = M.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Matrix.map_apply]
    change b.repr (c j) i = algebraMap ℤ ℚ (B.repr (t j) i)
    rw [←htc j]
    simp only [b,B,Basis.repr_reindex_apply]
    exact NumberField.integralBasis_repr_apply E₀ (t j) (e.symm i)
  have hdiscB : Algebra.discr ℚ b = (NumberField.discr E₀ : ℚ) := by
    rw [NumberField.coe_discr]
    change Algebra.discr ℚ (b₀.reindex e) = Algebra.discr ℚ b₀
    rw [Basis.coe_reindex,Algebra.discr_reindex]
  have hdisc : Algebra.discr ℚ c =
      ((M.det : ℤ):ℚ)^2 * (NumberField.discr E₀ : ℚ) := by
    rw [← b.toMatrix_map_vecMul c,Algebra.discr_of_matrix_vecMul,hm,hdiscB]
    have he : (M.map (algebraMap ℤ ℚ)).det=((M.det:ℤ):ℚ) :=
      (RingHom.map_det (algebraMap ℤ ℚ) M).symm
    rw [he]
  change Algebra.discr ℚ c = _
  rw [hdisc,←sq_abs ((M.det : ℤ):ℚ),←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,hglobal]

theorem monogenicMappedBasis4_abs_discr (hP : P.Monic) :
    |Algebra.discr ℚ (monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP)| =
      (globalYunIndex4 P hP : ℚ)^2 * |(NumberField.discr E₀ : ℚ)| := by
  rw [monogenicMappedBasis4_discr P hP,abs_mul,abs_of_nonneg (sq_nonneg _)]

end TruthMines.Results.GL4BeyondEndoscopy
