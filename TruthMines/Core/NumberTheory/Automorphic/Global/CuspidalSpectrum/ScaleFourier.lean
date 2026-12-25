/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SiegelCover
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.VectorHaar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]

/-- Independent idelic dilation of each actual additive vector coordinate. -/
def coordinateScale (t : I→Idele K) (x : I→Adele K) : I→Adele K :=
  fun i=>Idele.toAdele (t i)*x i

omit [Fintype I] in
theorem continuous_coordinateScale (t : I→Idele K) :
    Continuous (coordinateScale t) :=
  continuous_pi fun i=>continuous_const.mul (continuous_apply i)

omit [Fintype I] in
theorem coordinateScale_inv (t : I→Idele K) (x : I→Adele K) :
    coordinateScale (fun i=>(t i)⁻¹) (coordinateScale t x)=x := by
  funext i
  simp only [coordinateScale,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

theorem map_coordinateScale (t : I→Idele K) :
    (dxVec I K).map (coordinateScale t) =
      ENNReal.ofReal ((∏ i,Idele.moduleCharacter (t i))⁻¹) • dxVec I K := by
  let m := Fintype.card I
  let h := Fintype.equivFin I
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Adele K) h
  have hem : MeasurePreserving e (dxVec I K) (dxVec (Fin m) K) :=
    measurePreserving_piCongrLeft (fun _ => Adele.dx K) h
  let t' : Fin m→Idele K := fun i=>t (h.symm i)
  let g := ideleDiag t'
  have hg : determinantModulus m K g=∏ i : I,Idele.moduleCharacter (t i) := by
    rw [ideleDiag_detModulus]
    exact (h.symm.prod_comp (fun i : I=>Idele.moduleCharacter (t i)))
  have hc : (coordinateScale t) = e.symm ∘ vectorEquiv m g ∘ e := by
    funext x
    apply e.injective
    funext j
    have he (y : I→Adele K) (i : Fin m) : e y i=y (h.symm i) := by
      simp [e,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']
    change e (coordinateScale t x) j = e (e.symm (vectorEquiv m g (e x))) j
    rw [e.apply_symm_apply,he,vectorEquiv_apply]
    change Idele.toAdele (t (h.symm j))*x (h.symm j) =
      (Matrix.diagonal (fun i : Fin m=>Idele.toAdele (t' i))*ᵥ e x) j
    rw [Matrix.mulVec_diagonal,he]
  rw [hc,← Measure.map_map e.symm.measurable ((vectorEquiv m g).continuous.measurable.comp e.measurable),
    ← Measure.map_map (vectorEquiv m g).continuous.measurable e.measurable,hem.map_eq,
    map_vectorEquiv,hg,Measure.map_smul,hem.symm.map_eq]
  exact e.symm.measurable.aemeasurable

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
