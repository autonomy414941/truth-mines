/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalTransport
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameEquation

/-!
# Actual generator equation and zero mean of the regular curvature

On a normal radial tube, a small helical motion maps each
parallel frame to the genuine parallel frame at its image.
The verified tensor transformation theorem differentiates this
actual covariance and supplies the component slot action of the
helical generator. The complete period integral of the actual
ordinary generator derivative is zero by the fundamental theorem
of calculus.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology Interval

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open NormalChart4

open TruthMines.Core.Geometry.Lorentzian

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

theorem preparedCurvature_helical {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R η:ℝ} (hU:IsOpen U) (hR:0<R) (hRP:R≤P.R) (hη:0<η)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:∀ s∈Ioo (-η) η,MapsTo (c.helicalChartMap c Ω s) (radialCylinder U R) P.W)
    (hov:∀ s∈Ioo (-η) η,radialCylinder U R⊆c.helicalOverlap c Ω s)
    (hstrip:∀ z∈radialCylinder U R,c.helicalStripPoint z)
    (hstripQ:∀ s∈Ioo (-η) η,∀ z∈radialCylinder U R,
      c.helicalStripPoint (c.helicalChartMap c Ω s z))
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i:I) (j:Fin 3→I):
    D 0 (P.generatorCurvature Γ i j) z+
      Ω*∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) (P.generatorCurvature Γ i j) z=
      frameSlotAction5 (c.helicalGenerator Ω z) (fun a b=>P.generatorCurvature Γ a b z) i j :=by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  let B:=P.boost Γ
  have hV:IsOpen V:=(radialCylinder_open hU R).inter
    (isOpen_ne.preimage (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hsub:V⊆P.V:=fun _ hy=>⟨hWP hy.1,hy.2⟩
  have hmap(s:ℝ)(hs:s∈Ioo (-η) η)(y:E)(hy:y∈V):
      c.helicalChartMap c Ω s y∈P.V:=by
    refine ⟨hWQ s hs hy.1,?_⟩
    change c.helicalChartMap c Ω s y 1≠0
    rw [c.helicalChartMap_eq_block c hg.toGaussianNullVacuumData4 s (hstrip _ hy.1)]
    exact hy.2
  have hdB(y:E)(hy:y∈V):(B y).det≠0:=P.boost_det hg y (hsub hy)
  have hT(a:I)(b:Fin 3→I):ContDiffOn ℝ ∞
      (fun y=>c.affineFrameRiemann g (B y) y a b) P.V:=by
    refine (((allGeneratorFlat_iff P.W_open).mp (P.curv_flat hg hΩ a b)).1.mono
      inter_subset_left).congr ?_
    intro y hy
    exact (congrFun (congrFun (P.curv_eq hg hΩ y hy) a) b).symm
  have hframe(s:ℝ)(hs:s∈Ioo (-η) η)(y:E)(hy:y∈V):
      c.helicalJacobian c Ω s y*B y=
        B (c.helicalChartMap c Ω s y)*c.helicalJacobian c Ω s y:=
    P.preparedBoost_helical P hg s hU hR hRP hRP hWP (hWQ s hs) (hov s hs)
      hstrip (hstripQ s hs) hy.1
  have hzV:z∈V:=⟨hz,hr⟩
  have h:=c.helical_frameCurvature_ordinaryDerivative_equation hg.toGaussianNullVacuumData4
    hη hV (fun _ hy=>hstrip _ hy.1) (fun s hs _ hy=>hov s hs hy.1) B hdB
    (fun s hs y hy=>P.boost_det hg _ (hmap s hs y hy)) hframe
    (fun y hy a b=>((hT a b).contDiffAt (P.V_open.mem_nhds (hsub hy))).differentiableAt (by simp))
    (fun s hs y hy a b=>((hT a b).contDiffAt (P.V_open.mem_nhds (hmap s hs y hy))).differentiableAt (by simp))
    hzV (fun a b=>((D_smooth P.V_open (hT a b) 0).contDiffAt
      (P.V_open.mem_nhds (hsub hzV))).differentiableAt (by simp)) i j
  let A:=ordinaryGeneratorDerivative (fun y=>c.affineFrameRiemann g (B y) y)
  have hA(a:I)(b:Fin 3→I)(y:E)(hy:y∈P.V):A y a b=P.generatorCurvature Γ a b y:=by
    have he:(fun x=>c.affineFrameRiemann g (B x) x a b)=ᶠ[𝓝 y]
        (fun x=>P.curv Γ x a b):=by
      filter_upwards [P.V_open.mem_nhds hy] with x hx
      exact (congrFun (congrFun (P.curv_eq hg hΩ x hx) a) b).symm
    exact D_congr_nhds he 0
  have he:(fun y=>A y i j)=ᶠ[𝓝 z]P.generatorCurvature Γ i j:=by
    filter_upwards [P.V_open.mem_nhds (hsub hzV)] with y hy
    exact hA i j y hy
  have ht:A z=fun a b=>P.generatorCurvature Γ a b z:=
    funext fun a=>funext fun b=>hA a b z (hsub hzV)
  change D 0 (fun y=>A y i j) z+
    Ω*∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) (fun y=>A y i j) z=
      frameSlotAction5 (c.helicalGenerator Ω z) (A z) i j at h
  simp_rw [D_congr_nhds he,ht] at h
  exact h

theorem preparedCurvature_zero_mean {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {z:E} (hz:z∈P.V) (i:I) (j:Fin 3→I):
    (∫ v in 0..HorizonShell4.period Ω,
      P.generatorCurvature Γ i j (HorizonShell4.vTranslationFlow v z))=0 :=by
  apply ordinaryGeneratorDerivative_zero_mean z i j
  · intro v
    have hv:HorizonShell4.vTranslationFlow v z∈P.V:=by
      rw [HorizonShell4.vTranslationFlow_eq_add]
      exact (P.V_time hP z v).mp hz
    exact ((((allGeneratorFlat_iff P.W_open).mp (P.curv_flat hg hΩ i j)).1.mono
      inter_subset_left).contDiffAt (P.V_open.mem_nhds hv)).of_le (by norm_num)
  · rw [HorizonShell4.vTranslationFlow_eq_add]
    exact congrFun (congrFun (P.curv_periodic hg hΩ hP hz) i) j

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
