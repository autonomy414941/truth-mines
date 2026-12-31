/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedPeriodicity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameNaturality
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameTensor

/-!
# Actual prepared-frame covariance on normal overlap strips

The prepared frames are the actual radial initial-value solutions.
On a normal overlap strip the helical map preserves the radius
and its Jacobian is angular-only. Thus the existing radial
parallel uniqueness theorem and boost commutation prove the
actual boosted-frame intertwiner. The case of helical parameter
zero is exactly the transition between two arbitrary normal
charts. No curvature or transport intertwining is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

open TruthMines.Core.Geometry.Lorentzian

lemma proj4_radialScale_zero (z:E):
    proj4 (radialScale 0 z)=angularBaseCLM (angularProjectionCLM z) :=by
  funext a
  refine Fin.cases ?_ (fun b=>?_) a
  · simp [proj4]
  · rw [angularBaseCLM_apply]
    change radialScale 0 z b.succ.succ=z (angularIndex b)
    rw [radialScale_other 0 _ (by fin_cases b <;> decide)]
    rfl

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartCalibration_eq_projected_on_strip (Γ:E4→ℝ) {z:E}
    (hz:c.helicalStripPoint z):
    c.chartCalibration Γ z=c.projectedCalibration Γ z :=by
  let q:=c.coord.symm (angularBaseCLM (angularProjectionCLM z))
  have hq:c.horizonSectionPoint z=q:=by
    unfold horizonSectionPoint q
    rw [proj4_radialScale_zero]
  have hqr:c.spacetimeInverse z=embed4 (z 0) (S.normalRay (z 1) q):=by
    have h:=c.helicalStripPoint_coordinate hz
    change embed4 (z 0) (Fin.cases (z 1) (fun a:Fin 3=>q (c.index.succAbove a)))=z at h
    calc
      c.spacetimeInverse z=c.spacetimeInverse (embed4 (z 0)
        (Fin.cases (z 1) (fun a:Fin 3=>q (c.index.succAbove a)))):=congrArg c.spacetimeInverse h.symm
      _=embed4 (z 0) (S.normalRay (z 1) q):=by
        unfold spacetimeInverse
        rw [proj4_embed4,c.inverse_on_normalRay (c.helicalStripPoint_base hz) hz.2.1 hz.2.2,
          embed4_zero_coord]
  unfold chartCalibration projectedCalibration
  rw [hq,hqr,proj4_embed4,S.normalProjection_normalRay (c.helicalStripPoint_base hz) hz.2.1]

end NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

lemma boost_eq_affineFrame (Γ:E4→ℝ) {z:E} (hz:c.helicalStripPoint z):
    P.boost Γ z=affineFrameMatrix P.F (z 1) (radialScale 0 z)*c.calibratedBoost Γ z:=by
  ext a i
  rw [c.calibratedBoost_eq_diagonal,Matrix.mul_diagonal]
  unfold boost boostedParallelFrame parallelScale signedBoostScale affineFrameMatrix frame liftedRadialFrame
  rw [c.chartCalibration_eq_projected_on_strip Γ hz]
  ring

theorem preparedBoost_helical {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (s:ℝ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hR:0<R) (hRP:R≤P.R) (hRQ:R≤Q.R)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:MapsTo (c.helicalChartMap d Ω s) (radialCylinder U R) Q.W)
    (hov:radialCylinder U R⊆c.helicalOverlap d Ω s)
    (hstrip:∀ z∈radialCylinder U R,c.helicalStripPoint z)
    (hstripQ:∀ z∈radialCylinder U R,d.helicalStripPoint (c.helicalChartMap d Ω s z))
    {z:E} (hz:z∈radialCylinder U R):
    c.helicalJacobian d Ω s z*P.boost Γ z=
      Q.boost Γ (c.helicalChartMap d Ω s z)*c.helicalJacobian d Ω s z :=by
  let W:=radialCylinder U R
  let z₀:=radialScale 0 z
  let w₀:=c.helicalChartMap d Ω s z₀
  let w:=c.helicalChartMap d Ω s z
  have ho:=radialCylinder_open hU R
  have hz₀:z₀∈W:=radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩
  have hz₀r:z₀ 1=0:=by simp [z₀]
  have hw₀r:w₀ 1=0:=by
    unfold w₀
    rw [c.helicalChartMap_eq_block d hg.toGaussianNullVacuumData4 s (hstrip _ hz₀)]
    exact hz₀r
  have hP0:z₀∈P.U:=by
    have h:radialScale 0 z₀∈P.U:=(hWP hz₀).1
    simpa only [z₀,radialScale_zero_scale] using h
  have hQ0:w₀∈Q.U:=by
    have h:radialScale 0 w₀∈Q.U:=(hWQ hz₀).1
    rwa [show radialScale 0 w₀=w₀ by simp [radialScale,hw₀r]] at h
  have hzline:∀ t∈Ioo (-R) R,z₀+t • e 1∈W:=by
    intro t ht
    refine ⟨?_,?_⟩
    · have he:radialScale 0 (z₀+t • e 1)=z₀:=by
        funext i
        by_cases hi:i=1
        · subst i; simp [hz₀r]
        · rw [radialScale_other 0 _ hi];simp [e,hi]
      rw [he]
      exact hz.1
    · simpa [hz₀r,e] using abs_lt.mpr ht
  have hr:z 1∈Ioo (-R) R:=abs_lt.mp hz.2
  have hframe:=c.helical_parallel_frame d hg.toGaussianNullVacuumData4 s hR ho hov hstrip
    hzline (P.init_F _ hP0) (Q.init_F _ hQ0)
    (fun t ht i a=>P.ode_F t ⟨lt_of_le_of_lt (neg_le_neg hRP) ht.1,ht.2.trans_le hRP⟩ _ hP0 i a)
    (fun t ht i a=>Q.ode_F t ⟨lt_of_le_of_lt (neg_le_neg hRQ) ht.1,ht.2.trans_le hRQ⟩ _ hQ0 i a) hr
  have hzadd:z₀+z 1 • e 1=z:=NormalChart4.radialScale_add_self z
  rw [hzadd] at hframe
  have hwadd:w=w₀+z 1 • e 1:=by
    calc
      w=c.helicalChartMap d Ω s (z₀+z 1 • e 1):=congrArg (c.helicalChartMap d Ω s) hzadd.symm
      _=_:=c.helicalChartMap_radial_add d hg.toGaussianNullVacuumData4 s _ (hstrip _ hz₀)
        (hstrip _ (hzline _ hr))
  have hwr:w 1=z 1:=by rw [hwadd];simp [hw₀r,e]
  have hwbase:radialScale 0 w=w₀:=by
    funext i
    by_cases hi:i=1
    · subst i;simp [hw₀r]
    · rw [radialScale_other 0 _ hi,hwadd];simp [e,hi]
  have hj:c.helicalJacobian d Ω s z=c.helicalJacobian d Ω s z₀:=by
    apply c.helicalJacobian_angular_invariant d hg.toGaussianNullVacuumData4 s ho hov hstrip hz hz₀
    funext a
    exact (radialScale_other 0 z (by fin_cases a <;> decide)).symm
  have h:=c.helical_boosted_frame_intertwine d hg.toGaussianNullVacuumData4 hg.rot_invariant_Γ
    s ho hov hstrip hz hz₀ hframe
  rw [←P.boost_eq_affineFrame Γ (hstrip _ hz)] at h
  change c.helicalJacobian d Ω s z*P.boost Γ z=
    (affineFrameMatrix Q.F (z 1) w₀*d.calibratedBoost Γ w)*c.helicalJacobian d Ω s z₀ at h
  rw [←hwr,←hwbase,←Q.boost_eq_affineFrame Γ (hstripQ _ hz),←hj] at h
  exact h

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
