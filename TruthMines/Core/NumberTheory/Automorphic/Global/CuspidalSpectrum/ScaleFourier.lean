/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CoordinateScale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]

omit [Fintype I] in
theorem coordinateScale_inv (t : I→Idele K) (x : I→Adele K) :
    coordinateScale (fun i=>(t i)⁻¹) (coordinateScale t x)=x := by
  funext i
  simp only [coordinateScale,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

/-- Arithmetic Fourier change of variables with independent idelic
dilations and the product of the true scalar modules. -/
theorem vecFourier_coordinateScale {f : (I→Adele K)→ℂ}
    (hf : Continuous f) (t : I→Idele K) (Y : I→Adele K) :
    vecFourier I K (fun X=>f (coordinateScale t X)) Y =
      (((∏ i,Idele.moduleCharacter (t i))⁻¹ : ℝ):ℂ) *
        vecFourier I K f (coordinateScale (fun i=>(t i)⁻¹) Y) := by
  let μ := dxVec I K
  let t' := fun i=>(t i)⁻¹
  let g (X : I→Adele K) := f X * Adele.psi (-(∑ i,coordinateScale t' Y i * X i))
  have hg : Continuous g := hf.mul (Adele.continuous_psi.comp
    (continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))).neg)
  have hpoint (X : I→Adele K) :
      f (coordinateScale t X)*Adele.psi (-(∑ i,Y i*X i)) = g (coordinateScale t X) := by
    dsimp [g]
    congr 2
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    change Y i * X i = (Idele.toAdele (t i)⁻¹*Y i)*(Idele.toAdele (t i)*X i)
    calc
      _ = (Idele.toAdele (t i)⁻¹*Idele.toAdele (t i))*(Y i*X i) := by
        rw [←map_mul,inv_mul_cancel,map_one,one_mul]
      _ = _ := by ring
  unfold vecFourier
  simp_rw [hpoint]
  have hm := map_coordinateScale (K:=K) t
  rw [← integral_map (continuous_coordinateScale t).measurable.aemeasurable hg.aestronglyMeasurable,
    hm, integral_smul_measure]
  have hpos : 0 ≤ ((∏ i,Idele.moduleCharacter (t i))⁻¹ : ℝ) := by
    exact inv_nonneg.mpr (Finset.prod_nonneg fun i _=>(Idele.moduleCharacter_pos (t i)).le)
  simp [ENNReal.toReal_ofReal hpos,Complex.real_smul,g,t']

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
end
end
