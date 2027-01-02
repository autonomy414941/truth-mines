/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.Tactic

/-! Direct bounded-source specialization of the actual signed
Poisson first derivative estimate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem signed_poisson_bounded_source_gradient {r M N:ℝ}
    (hr:0<r)(hM:0≤M)(hN:0≤N):
    ∃C≥0,∀(c:Plane)(u:Plane→ℝ),ContDiffOn ℝ ∞ u (ball c (2*r))→
      (∀y∈closedBall c r,|u y|≤M)→
      (∀y∈ball c r,|Laplacian.laplacian u y|≤N)→‖fderiv ℝ u c‖≤C:=by
  let B:=(Real.pi*r^2*N^(4:ℝ))^(1/4:ℝ)
  have hB:0≤B:=Real.rpow_nonneg (by positivity) _
  let C:=2*((surfaceMass*M/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*B)/(surfaceMass/2))
  refine ⟨C,by have H:=surfaceMass_pos;positivity,?_⟩
  intro c u hu hbound hsrc
  have H:=signed_poisson_fderiv_bound hr (by linarith: r<2*r) hu hbound
  obtain ⟨v,vs,_,ve⟩:=exists_smooth_disk_extension hr (by linarith:r<2*r) hu
  have hi:IntegrableOn (fun z=>|Laplacian.laplacian u z|^(4:ℝ)) (ball c r):=
    (continuous_integrableOn_ball ((laplacian_continuous vs).abs.rpow_const
      (fun _=>Or.inr (by norm_num: (0:ℝ)≤4))) c r).congr_fun
      (fun z hz=>by change |Laplacian.laplacian v z|^(4:ℝ)=|Laplacian.laplacian u z|^(4:ℝ); rw [ve hz]) measurableSet_ball
  have hP:(∫z in ball c r,|Laplacian.laplacian u z|^(4:ℝ))≤Real.pi*r^2*N^(4:ℝ):=by
    calc
      _≤(∫z in ball c r,N^(4:ℝ)):=by
        exact setIntegral_mono_on hi (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
          (fun z hz=>Real.rpow_le_rpow (abs_nonneg _) (hsrc z hz) (by norm_num))
      _=_:=by
        simp only [integral_const,smul_eq_mul,
          show (volume.restrict (ball c r)).real univ=volume.real (ball c r) by simp [measureReal_def]]
        rw [plane_ball_real_volume c hr.le]
  have hF:diskFourthNorm (Laplacian.laplacian u) c r≤B:=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun z hz=>Real.rpow_nonneg (abs_nonneg _) _)) hP (by norm_num)
  have hA:0≤2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ):=by have H:=surfaceMass_pos;positivity
  have hD:0≤surfaceMass/2:=by have H:=surfaceMass_pos;positivity
  exact H.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hF hA) _) hD) (by norm_num))

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
