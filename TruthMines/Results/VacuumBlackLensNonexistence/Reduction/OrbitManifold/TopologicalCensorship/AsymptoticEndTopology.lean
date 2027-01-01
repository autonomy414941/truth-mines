/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement.Spacetime
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.SphereSimplyConnected

/-! # Topology of the actual asymptotically Cartesian end

The end in the frozen spacetime data is homeomorphic to
`(ℝ × (R,∞)) × S³`. This statement uses neither exterior simple
connectedness nor the regular-orbit Gram hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold
namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.TopologicalCensorship
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Core.AlgebraicTopology.SeifertVanKampen

abbrev SpatialEuclidean := EuclideanSpace ℝ (Fin 4)
abbrev EndSphere := Metric.sphere (0 : SpatialEuclidean) 1

def endSpatial (x : Coord5) : SpatialEuclidean :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i=>x i.succ)

@[simp] theorem endSpatial_apply (x : Coord5) (i : Fin 4) :
    endSpatial x i=x i.succ := rfl

theorem norm_endSpatial (x : Coord5) : ‖endSpatial x‖=spatialRadius x := by
  rw [EuclideanSpace.norm_eq]
  simp [spatialRadius,Real.norm_eq_abs,sq_abs,Fin.sum_univ_four]

theorem continuous_endSpatial : Continuous endSpatial :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun i=>continuous_apply i.succ)

private def endAssemble (t : ℝ) (v : SpatialEuclidean) : Coord5 :=
  Fin.cases t (fun i=>v i)

@[simp] private theorem endAssemble_zero (t : ℝ) (v : SpatialEuclidean) :
    endAssemble t v 0=t := rfl

@[simp] private theorem endAssemble_succ (t : ℝ) (v : SpatialEuclidean) (i : Fin 4) :
    endAssemble t v i.succ=v i := rfl

@[simp] private theorem endSpatial_assemble (t : ℝ) (v : SpatialEuclidean) :
    endSpatial (endAssemble t v)=v := by
  ext i
  rfl

private theorem radius_assemble (t : ℝ) (v : SpatialEuclidean) :
    spatialRadius (endAssemble t v)=‖v‖ := by
  rw [← norm_endSpatial,endSpatial_assemble]

private theorem continuous_endAssemble :
    Continuous (fun p : ℝ×SpatialEuclidean=>endAssemble p.1 p.2) := by
  refine continuous_pi fun i=>?_
  refine Fin.cases ?_ (fun j=>?_) i
  · exact continuous_fst
  · exact (EuclideanSpace.proj j).continuous.comp continuous_snd

def endPolarHomeo (R : ℝ) (hR : 0<R) :
    endDomain R ≃ₜ (ℝ×Set.Ioi R)×EndSphere where
  toFun x := ((x.1 0,⟨spatialRadius x.1,x.2⟩),
    ⟨(spatialRadius x.1)⁻¹ • endSpatial x.1,by
      have hp : 0<spatialRadius x.1 := hR.trans x.2
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp),norm_endSpatial,inv_mul_cancel₀ hp.ne']⟩)
  invFun z := ⟨endAssemble z.1.1 (z.1.2.1 • z.2.1),by
    have hp : 0<z.1.2.1 := hR.trans z.1.2.2
    have hy : ‖z.2.1‖=1 := by simpa using z.2.2
    change R<spatialRadius _
    rw [radius_assemble,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hy,mul_one]
    exact z.1.2.2⟩
  left_inv x := by
    have hp : 0<spatialRadius x.1 := hR.trans x.2
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simp [smul_smul,mul_inv_cancel₀ hp.ne']
  right_inv z := by
    have hp : 0<z.1.2.1 := hR.trans z.1.2.2
    have hy : ‖z.2.1‖=1 := by simpa using z.2.2
    have hr : spatialRadius (endAssemble z.1.1 (z.1.2.1 • z.2.1))=z.1.2.1 := by
      rw [radius_assemble,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hy,mul_one]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact Subtype.ext hr
    · apply Subtype.ext
      change (spatialRadius (endAssemble z.1.1 (z.1.2.1 • z.2.1)))⁻¹ •
        endSpatial (endAssemble z.1.1 (z.1.2.1 • z.2.1))=z.2.1
      rw [hr,endSpatial_assemble,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  continuous_toFun := by
    have hr : Continuous (fun x : endDomain R=>spatialRadius x.1) := by
      rw [show (fun x : endDomain R=>spatialRadius x.1)=
        (fun x=>‖endSpatial x.1‖) from funext fun x=>(norm_endSpatial x.1).symm]
      exact (continuous_endSpatial.comp continuous_subtype_val).norm
    have hn : ∀ x : endDomain R,spatialRadius x.1≠0 :=
      fun x=>(hR.trans x.2).ne'
    exact (((continuous_apply 0).comp continuous_subtype_val).prodMk
      (hr.subtype_mk _)).prodMk
      (((hr.inv₀ hn).smul (continuous_endSpatial.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_endAssemble.comp ?_) _
    exact (continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))

theorem endDomain_simplyConnected {R : ℝ} (hR : 0<R) :
    SimplyConnectedSpace (endDomain R) := by
  haveI : SimplyConnectedSpace EndSphere := simplyConnectedSpace_unitSphere_euclidean 1
  haveI : ContractibleSpace (Set.Ioi R) :=
    (convex_Ioi R).contractibleSpace ⟨R+1,by simp⟩
  obtain ⟨eR⟩ := ContractibleSpace.hequiv_unit ℝ
  obtain ⟨er⟩ := ContractibleSpace.hequiv_unit (Set.Ioi R)
  let e := (eR.prodCongr er).prodCongr (ContinuousMap.HomotopyEquiv.refl EndSphere)
  haveI : SimplyConnectedSpace ((Unit×Unit)×EndSphere) := by
    let f : ((Unit×Unit)×EndSphere) ≃ₜ EndSphere :=
      { toFun := Prod.snd
        invFun := fun y=>(((),()),y)
        left_inv := by rintro ⟨⟨⟨⟩,⟨⟩⟩,y⟩; rfl
        right_inv := fun _=>rfl
        continuous_toFun := continuous_snd
        continuous_invFun := continuous_const.prodMk continuous_id }
    exact f.toHomotopyEquiv.simplyConnectedSpace
  haveI : SimplyConnectedSpace ((ℝ×Set.Ioi R)×EndSphere) :=
    e.simplyConnectedSpace
  exact (endPolarHomeo R hR).toHomotopyEquiv.simplyConnectedSpace

def endChartHomeo (S : SmoothVacuumBlackHoleExterior) :
    endDomain S.R_end ≃ₜ endRegionOf S.endChart S.R_end where
  toFun x := ⟨S.endChart x,⟨x,x.2,rfl⟩⟩
  invFun p := ⟨S.endChartInv p,by
    obtain ⟨x,hx,he⟩ := p.2
    change S.R_end<spatialRadius (S.endChartInv p)
    rw [← he,S.endChart_left_inv x hx]
    exact hx⟩
  left_inv x := Subtype.ext (S.endChart_left_inv x x.2)
  right_inv p := Subtype.ext (S.endChart_right_inv p p.2)
  continuous_toFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_restrict.mp S.endChart_smooth.continuousOn) _
  continuous_invFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_restrict.mp S.endChartInv_smooth.continuousOn) _

theorem endRegion_simplyConnected (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace (endRegionOf S.endChart S.R_end) := by
  haveI := endDomain_simplyConnected S.R_end_pos
  exact (endChartHomeo S).symm.toHomotopyEquiv.simplyConnectedSpace

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.TopologicalCensorship
