/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogSystem
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalTube

/-!
# The actual helical equation in each signed logarithmic chart

The frozen rotation invariance of the calibration implies that
the angular rotation derivative of the actual chart calibration
vanishes. Thus the additional radial derivative in the angular
scaled frame cancels exactly in the helical equation. The
negative affine side reverses the generator direction and its
sign is retained. The mixed-slot generator remains the actual
one evaluated at the affine point.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology Interval

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open NormalChart4
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma angularProjection_affineFromLog (Γ:E4→ℝ) (sgn:ℝ) (z:E):
    angularProjectionCLM (c.chartAffineFromLog Γ sgn z)=angularProjectionCLM z:=by
  funext a
  exact c.chartAffineFromLog_angular Γ sgn z
    (by fin_cases a <;> decide) (by fin_cases a <;> decide)

lemma chartRotGenerator_affineFromLog (Γ:E4→ℝ) (sgn:ℝ) (z:E):
    c.chartRotGenerator (c.chartAffineFromLog Γ sgn z)=c.chartRotGenerator z:=by
  unfold chartRotGenerator
  rw [c.angularProjection_affineFromLog]

lemma helicalGamma_invariant {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (s:ℝ) {z:E}
    (hz:z∈c.helicalOverlap c Ω s) (hstrip:c.helicalStripPoint z)
    (hstrip':c.helicalStripPoint (c.helicalChartMap c Ω s z)):
    c.chartCalibration Γ (c.helicalChartMap c Ω s z)=c.chartCalibration Γ z :=by
  rw [c.chartCalibration_eq_projected_on_strip Γ hstrip',
    c.chartCalibration_eq_projected_on_strip Γ hstrip]
  unfold projectedCalibration
  rw [c.helicalChartMap_inverse c Ω s hz]
  simp only [HorizonShell4.stationaryFlow,proj4_embed4]
  rw [S.normalProjection_rotFlow hg.toGaussianNullVacuumData4 s
    (c.spacetimeInverse_mapsTo hz.1).1,
    hg.rot_invariant_Γ _ _ (S.normalProjection_mem (c.spacetimeInverse_mapsTo hz.1).1)]

end NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma calibration_rotation_deriv_zero {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R η:ℝ} (_hR:0<R) (hη:0<η)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:∀ s∈Ioo (-η) η,MapsTo (c.helicalChartMap c Ω s) (radialCylinder U R) P.W)
    (hov:∀ s∈Ioo (-η) η,radialCylinder U R⊆c.helicalOverlap c Ω s)
    {z:E} (hz:z∈radialCylinder U R):
    ∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) (c.chartCalibration Γ) z=0 :=by
  have hstrip:=c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hWP hz)
  have hF:=c.helicalChartMap_hasDerivAt_zero hg.toGaussianNullVacuumData4 hstrip
  have h0:c.helicalChartMap c Ω 0 z=z:=c.helicalChartMap_zero_self Ω (P.W_sub (hWP hz))
  have hG:=((c.chartCalibration_smooth hg.smooth_Γ P.W_sub).contDiffAt
    (P.W_open.mem_nhds (hWP hz))).differentiableAt (by simp)
  have hG':HasFDerivAt (c.chartCalibration Γ) (fderiv ℝ (c.chartCalibration Γ) z)
      (c.helicalChartMap c Ω 0 z):=by rw [h0];exact hG.hasFDerivAt
  have hd:=hG'.comp_hasDerivAt 0 hF
  have he:(fun s=>c.chartCalibration Γ (c.helicalChartMap c Ω s z))=ᶠ[𝓝 (0:ℝ)]
      (fun _=>c.chartCalibration Γ z):=by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-η) η from ⟨by linarith,hη⟩)] with s hs
    exact c.helicalGamma_invariant hg s (hov s hs hz) hstrip
      (c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hWQ s hs hz))
  have hh:=hd.unique ((hasDerivAt_const (0:ℝ) (c.chartCalibration Γ z)).congr_of_eventuallyEq he)
  rw [c.helicalVelocity_fderiv,c.chartCalibration_time_derivative Γ z hG,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hΩ

lemma log_generator_direction {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f P.V)
    {z:E} (hz:z∈P.logDomain Γ):
    sgn*D 0 (f∘c.chartAffineFromLog Γ sgn) z=D 0 f (c.chartAffineFromLog Γ sgn z) :=by
  let y:=c.chartAffineFromLog Γ sgn z
  have h:=P.log_direction hg hP hs hf hz 0
  have hG:=c.chartLogDomain_gamma_pos hg P.pos_R P.W_sub hz
  have hsgn:sgn*sgn=1:=by rcases hs with rfl|rfl <;> norm_num
  have hs0:sgn≠0:=by rcases hs with rfl|rfl <;> norm_num
  have hscale:c.chartCalibration Γ y/y 1=sgn*Real.exp (z 1):=by
    unfold y
    rw [c.chartAffineFromLog_gamma,c.chartAffineFromLog_radial,Real.exp_neg]
    field_simp [hG.ne',hs0,Real.exp_ne_zero]
    nlinarith only [hsgn]
  rw [cylDirection_eq_fderiv] at h
  change Real.exp (z 1)*D 0 (f∘c.chartAffineFromLog Γ sgn) z=
      fderiv ℝ f y ((c.chartCalibration Γ y/y 1) • e 0) at h
  rw [hscale,map_smul,smul_eq_mul] at h
  change Real.exp (z 1)*D 0 (f∘c.chartAffineFromLog Γ sgn) z=
    sgn*Real.exp (z 1)*D 0 f y at h
  have he:Real.exp (z 1)*D 0 (f∘c.chartAffineFromLog Γ sgn) z=
      Real.exp (z 1)*(sgn*D 0 f y):=by linarith only [h]
  have hd: D 0 (f∘c.chartAffineFromLog Γ sgn) z=sgn*D 0 f y:=
    mul_left_cancel₀ (Real.exp_ne_zero _) he
  rw [hd,←mul_assoc,hsgn,one_mul]

lemma log_rotation_direction {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f P.V)
    {z:E} (hz:z∈P.logDomain Γ)
    (hG:∑ a:Fin 3,c.chartRotGenerator (c.chartAffineFromLog Γ sgn z) a*
      D (angularIndex a) (c.chartCalibration Γ) (c.chartAffineFromLog Γ sgn z)=0):
    (∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) (f∘c.chartAffineFromLog Γ sgn) z)=
      ∑ a:Fin 3,c.chartRotGenerator (c.chartAffineFromLog Γ sgn z) a*
        D (angularIndex a) f (c.chartAffineFromLog Γ sgn z) :=by
  let y:=c.chartAffineFromLog Γ sgn z
  let γ:=c.chartCalibration Γ
  have hd(a:Fin 3):D (angularIndex a) (f∘c.chartAffineFromLog Γ sgn) z=
      D (angularIndex a) f y+(y 1/γ y*D (angularIndex a) γ y)*D 1 f y:=by
    have h:=P.log_direction hg hP hs hf hz (angularIndex a)
    have h0:angularIndex a≠0:=by fin_cases a <;> decide
    have h1:angularIndex a≠1:=by fin_cases a <;> decide
    rw [cylDirection_eq_fderiv] at h
    simp only [logBasisScale,h0,ite_false,one_mul,chartScaledFrame,h1,map_add,map_smul,smul_eq_mul] at h
    exact h
  rw [←c.chartRotGenerator_affineFromLog Γ sgn z]
  simp only [hd,mul_add,Finset.sum_add_distrib]
  have hs0:(∑ a:Fin 3,c.chartRotGenerator y a*
      ((y 1/γ y*D (angularIndex a) γ y)*D 1 f y))=
      (y 1/γ y*D 1 f y)*(∑ a:Fin 3,c.chartRotGenerator y a*D (angularIndex a) γ y):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  change _+_=_
  rw [hs0,show (∑ a:Fin 3,c.chartRotGenerator y a*D (angularIndex a) γ y)=0 from hG,
    mul_zero,add_zero]

theorem logCurvature_helical {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {U:Set E} {R η:ℝ} (hU:IsOpen U) (hR:0<R) (hRP:R≤P.R) (hη:0<η)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:∀ s∈Ioo (-η) η,MapsTo (c.helicalChartMap c Ω s) (radialCylinder U R) P.W)
    (hov:∀ s∈Ioo (-η) η,radialCylinder U R⊆c.helicalOverlap c Ω s)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈P.logDomain Γ)
    (hy:c.chartAffineFromLog Γ sgn z∈radialCylinder U R) (i:I) (j:Fin 3→I):
    sgn*D 0 (P.logVariation Γ sgn (.curv i j)) z+
      Ω*∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) (P.logVariation Γ sgn (.curv i j)) z=
      frameSlotAction5 (c.helicalGenerator Ω (c.chartAffineFromLog Γ sgn z))
        (fun a b=>P.logVariation Γ sgn (.curv a b) z) i j :=by
  let y:=c.chartAffineFromLog Γ sgn z
  have hv:y∈P.V:=P.log_maps hg hP hs hz
  have hG:=P.calibration_rotation_deriv_zero hg hΩ hR hη hWP hWQ hov hy
  have h:=P.preparedCurvature_helical hg hΩ hU hR hRP hη hWP hWQ hov
    (fun _ ht=>c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hWP ht))
    (fun s hs _ ht=>c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hWQ s hs ht))
    hy hv.2 i j
  have hf:ContDiffOn ℝ ∞ (P.generatorCurvature Γ i j) P.V:=P.variation_smoothOn hg hΩ (.curv i j)
  change sgn*D 0 (P.generatorCurvature Γ i j∘c.chartAffineFromLog Γ sgn) z+
    Ω*∑ a:Fin 3,c.chartRotGenerator z a*
      D (angularIndex a) (P.generatorCurvature Γ i j∘c.chartAffineFromLog Γ sgn) z=_
  rw [P.log_generator_direction hg hP hs hf hz,P.log_rotation_direction hg hP hs hf hz hG]
  exact h

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
