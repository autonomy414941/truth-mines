/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicChartConnectionNaturality
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogHelical

/-!
# Exact transformation of the calibrated scaled directions

The actual normal-chart transition preserves the affine radius
and the frozen rotation-invariant calibration. Its angular block
is the only nontrivial Jacobian block. The radial correction in
each scaled angular field is exactly the calibration chain rule,
so the whole scaled frame transforms by the same actual angular
block. This applies to chart overlaps at helical parameter zero.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c d:NormalChart4 S)

theorem calibration_helical_cross {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (s:ℝ) {z:E}
    (hz:z∈c.helicalOverlap d Ω s) (hstrip:c.helicalStripPoint z)
    (hstrip':d.helicalStripPoint (c.helicalChartMap d Ω s z)):
    d.chartCalibration Γ (c.helicalChartMap d Ω s z)=c.chartCalibration Γ z :=by
  rw [d.chartCalibration_eq_projected_on_strip Γ hstrip',
    c.chartCalibration_eq_projected_on_strip Γ hstrip]
  unfold projectedCalibration
  rw [c.helicalChartMap_inverse d Ω s hz]
  simp only [HorizonShell4.stationaryFlow,proj4_embed4]
  rw [S.normalProjection_rotFlow hg.toGaussianNullVacuumData4 s
    (c.spacetimeInverse_mapsTo hz.1).1,
    hg.rot_invariant_Γ _ _ (S.normalProjection_mem (c.spacetimeInverse_mapsTo hz.1).1)]

theorem scaledFrame_helical_cross {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (s:ℝ)
    {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    (hov:U⊆c.helicalOverlap d Ω s)
    (hm:MapsTo (c.helicalChartMap d Ω s) U V)
    (hstrip:∀ z∈U,c.helicalStripPoint z) (hstrip':∀ z∈V,d.helicalStripPoint z)
    (hc:ContDiffOn ℝ ∞ (c.chartCalibration Γ) U)
    (hd:ContDiffOn ℝ ∞ (d.chartCalibration Γ) V)
    {z:E} (hz:z∈U) :
    c.helicalJacobian d Ω s z*c.scaledFrameMatrix Γ z=
      d.scaledFrameMatrix Γ (c.helicalChartMap d Ω s z)*c.helicalJacobian d Ω s z:=by
  let F:=c.helicalChartMap d Ω s
  let J:=c.helicalJacobian d Ω s z
  let w:=F z
  let G:=c.chartCalibration Γ
  let H:=d.chartCalibration Γ
  have hG:G z=H w:=(c.calibration_helical_cross d hg s (hov hz) (hstrip _ hz)
    (hstrip' _ (hm hz))).symm
  have hr:w 1=z 1:=by rw [show w=c.helicalBlockMap d Ω s z from
    c.helicalChartMap_eq_block d hg.toGaussianNullVacuumData4 s (hstrip _ hz)];rfl
  have h0r(a:I):J 0 a=e 0 a:=c.helicalJacobian_time_row d hg.toGaussianNullVacuumData4 s hU hov hstrip hz a
  have h1r(a:I):J 1 a=e 1 a:=c.helicalJacobian_radial_row d hg.toGaussianNullVacuumData4 s hU hov hstrip hz a
  have h0c(a:I):J a 0=e 0 a:=c.helicalJacobian_time_column d hg.toGaussianNullVacuumData4 s hU hov hstrip hz a
  have h1c(a:I):J a 1=e 1 a:=c.helicalJacobian_radial_column d hg.toGaussianNullVacuumData4 s hU hov hstrip hz a
  have hD(i:I):D i G z=∑ a:I,J a i*D a H w:=by
    have he:G=ᶠ[𝓝 z]H∘F:=by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact (c.calibration_helical_cross d hg s (hov hy) (hstrip _ hy) (hstrip' _ (hm hy))).symm
    rw [D_congr_nhds he,chartD_comp
      (((c.helicalChartMap_smooth d Ω s).contDiffAt
        ((c.helicalOverlap_open d Ω s).mem_nhds (hov hz))).differentiableAt (by simp))
      (((hd.contDiffAt (hV.mem_nhds (hm hz))).differentiableAt (by simp)))]
  ext a i
  change (∑ b:I,J a b*c.chartScaledFrame Γ z i b)=
    ∑ b:I,d.chartScaledFrame Γ w b a*J b i
  by_cases hi:i=0
  · subst i
    simp only [chartScaledFrame,ite_true,Pi.smul_apply,smul_eq_mul,hG,←hr,h0c,e,Pi.single_apply]
    simp [Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
    change J a 0*(G z/w 1)=H w/w 1*e 0 a
    rw [h0c,hG]
    ring
  · by_cases hj:i=1
    · subst i
      simp only [chartScaledFrame,hi,ite_false,ite_true,Pi.smul_apply,smul_eq_mul,←hr,h1c,e,Pi.single_apply]
      simp [Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
      change J a 1*w 1=w 1*e 1 a
      rw [h1c]
      ring
    · have hJ0:J 0 i=0:=by rw [h0r];simp [e,hi]
      have hJ1:J 1 i=0:=by rw [h1r];simp [e,hj]
      have hsum:(∑ b:I,J a b*(e i b+(z 1/G z*D i G z)*e 1 b))=
          J a i+(z 1/G z*D i G z)*e 1 a:=by
        simp only [mul_add,Finset.sum_add_distrib,e,Pi.single_apply,mul_ite,mul_one,mul_zero]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        rw [h1c]
        by_cases ha:a=1 <;> simp [e,Pi.single_apply,ha]
      rw [show c.chartScaledFrame Γ z i=e i+(z 1/G z*D i G z) • e 1 from by simp [chartScaledFrame,hi,hj,G]]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [hsum,hG,←hr,hD]
      have hR:(∑ b:I,d.chartScaledFrame Γ w b a*J b i)=
          ∑ b:I,(e b a+(w 1/H w*D b H w)*e 1 a)*J b i:=by
        refine Finset.sum_congr rfl fun b _=>?_
        by_cases hb:b=0
        · subst b;simp [hJ0]
        by_cases hb':b=1
        · subst b;simp [hJ1]
        · simp [chartScaledFrame,hb,hb',H]
      rw [hR]
      simp only [add_mul,Finset.sum_add_distrib]
      have hE:(∑ b:I,e b a*J b i)=J a i:=by
        simp [e,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
      rw [hE,Finset.mul_sum,Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _=>by ring

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
