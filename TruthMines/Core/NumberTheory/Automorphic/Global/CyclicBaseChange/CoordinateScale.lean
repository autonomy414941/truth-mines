/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.VectorHaar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]

/-- Independent idelic dilation of each actual additive vector coordinate. -/
def coordinateScale (t : I→Idele K) (x : I→Adele K) : I→Adele K :=
  fun i=>Idele.toAdele (t i)*x i

omit [Fintype I] in
theorem continuous_coordinateScale (t : I→Idele K) :
    Continuous (coordinateScale t) :=
  continuous_pi fun i=>continuous_const.mul (continuous_apply i)

theorem map_coordinateScale (t : I→Idele K) :
    (dxVec I K).map (coordinateScale t) =
      ENNReal.ofReal ((∏ i,Idele.moduleCharacter (t i))⁻¹) • dxVec I K := by
  let m := Fintype.card I
  let h := Fintype.equivFin I
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Adele K) h
  have hem : MeasurePreserving e (dxVec I K) (dxVec (Fin m) K) :=
    measurePreserving_piCongrLeft (fun _ => Adele.dx K) h
  let t' : Fin m→Idele K := fun i=>t (h.symm i)
  let g : AdelicGL m K := Gn.diag (fun i=>Idele.unitsEquiv (t' i))
  have hg : determinantModulus m K g=∏ i : I,Idele.moduleCharacter (t i) := by
    change (Idele.moduleCharacter.comp Idele.unitsEquiv.symm.toMonoidHom) (Gn.det (Gn.diag _))=_
    rw [Gn.det_diag,map_prod]
    simpa [t'] using (h.symm.prod_comp (fun i : I=>Idele.moduleCharacter (t i)))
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

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
end
end
