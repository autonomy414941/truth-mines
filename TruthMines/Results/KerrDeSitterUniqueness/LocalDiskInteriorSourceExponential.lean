/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSubcriticalArea
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSubcriticalArea
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskConformalExponentialTransfer
import Mathlib.Tactic

/-! # The interior small-source exponential estimate

A small ordinary superharmonic source mass gives any prescribed
finite exponential order after choosing a sufficiently small disk.
The regular field needs only its absolute L1 moment and genuine
Dirichlet energy bound. The output constant is chosen before the two
functions, so this is directly usable for a varying family.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem disk_small_source_conformal_exponential {R E Mq Mp k:ℝ}
    (hR:0<R)(hE:0≤E)(_hMq:0≤Mq)(_hMp:0≤Mp)(hk:0<k):
    ∃C≥0,∀(p q:Plane→ℝ),
      ContDiffOn ℝ ∞ p (ball 0 (4*R))→ContDiffOn ℝ ∞ q (ball 0 (4*R))→
      (∀z∈ball 0 (2*R),Δ q z≤0)→
      (∫z in ball (0:Plane) (2*R),|q z|)≤Mq→
      (∫z in ball (0:Plane) (2*R),-Δ q z)≤surfaceMass/(2*k)→
      diskDirichletEnergy p 0 R≤E→(∫z in ball (0:Plane) R,|p z|)≤Mp→
      IntegrableOn (fun z=>Real.exp (k*(q z-p z))) (ball 0 R)∧
      (∫z in ball (0:Plane) R,Real.exp (k*(q z-p z)))≤C:=by
  let Cq:=Real.exp ((2*k)*((8/(2*R)^2*Mq)/surfaceMass))*subcriticalDiskAreaConstant (2*R) 1
  let A:=Real.exp ((2*k)*(Mp/volume.real (ball (0:Plane) R)))
  obtain ⟨Cp,hCp,HP⟩:=diskMean_boundedEnergy_exponential hR (S:=4*R)
    (by linarith) hE (s:=2*k) (by positivity) (0:Plane)
  have hC0:0≤subcriticalDiskAreaConstant (2*R) 1:=by
    unfold subcriticalDiskAreaConstant
    exact integral_nonneg (fun z=>subcriticalAreaMajorant_nonneg (by positivity) z)
  have hCq:0≤Cq:=mul_nonneg (Real.exp_nonneg _) hC0
  refine ⟨Cq^(1/2:ℝ)*(A*Cp)^(1/2:ℝ),by positivity,?_⟩
  intro p q hp hq hneg hmass hsource hgrad hpmass
  have hsmall:(2*k)*(∫z in ball (0:Plane) (2*R),-Δ q z)≤(1:ℝ)*surfaceMass:=by
    calc
      _≤(2*k)*(surfaceMass/(2*k)):=mul_le_mul_of_nonneg_left hsource (by positivity)
      _=1*surfaceMass:=by field_simp [hk.ne']
  have Hq:=superharmonic_subcritical_exp_area (show 0<2*R by positivity)
    (show 2*R<4*R by linarith) (s:=2*k) (by positivity) (p0:=1)
    (by norm_num) (by norm_num) (0:Plane) hq hneg hsmall
  have hradius:(2*R)/2=R:=by ring
  rw [hradius] at Hq
  have hmean:localMeanBound q 0 (2*R)≤(8/(2*R)^2*Mq)/surfaceMass:=by
    unfold localMeanBound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by positivity)) surfaceMass_pos.le
  have hqBound:(∫z in ball (0:Plane) R,Real.exp ((2*k)*q z))≤Cq:=
    Hq.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by positivity)))
      hC0)
  obtain ⟨hi,hpbound⟩:=HP p hp hgrad
  have hpm:=diskMean_abs_le_mass (0:Plane) hR hpmass
  have hpc:ContinuousOn p (closedBall 0 R):=hp.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hqc:ContinuousOn q (closedBall 0 R):=hq.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hInt:IntegrableOn (fun z=>Real.exp ((2*k)*|p z|)) (ball 0 R):=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpc.abs)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpBound:(∫z in ball (0:Plane) R,Real.exp ((2*k)*|p z|))≤A*Cp:=by
    calc
      _≤∫z in ball (0:Plane) R,A*Real.exp ((2*k)*|p z-diskMean p 0 R|):=by
        apply setIntegral_mono_on hInt (hi.const_mul _) measurableSet_ball
        intro z _
        dsimp [A]
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have H:=abs_add_le (p z-diskMean p 0 R) (diskMean p 0 R)
        rw [sub_add_cancel] at H
        nlinarith [mul_le_mul_of_nonneg_left hpm (show 0≤2*k by positivity),
          mul_le_mul_of_nonneg_left H (show 0≤2*k by positivity)]
      _≤A*Cp:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hpbound (Real.exp_nonneg _)
  have hs:0≤A*Cp:=by positivity
  have e1:k*(2*k)/(2*k-k)=2*k:=by field_simp [hk.ne']; ring
  have e2:k/(2*k)=1/2:=by field_simp [hk.ne']
  have e3:(2*k-k)/(2*k)=1/2:=by field_simp [hk.ne']; ring
  have H:=disk_conformal_exponential_holder (0:Plane) hk (show k<2*k by linarith)
    hCq hs hpc hqc hqBound (by rw [e1];exact hpBound)
  rw [e2,e3] at H
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
