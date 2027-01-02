/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityLocal
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.Tactic

/-! The conditional boundary comparison also controls the actual
logarithmic density mean on an interior reference disk. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem boundaryReferenceDisk_geometry {r:ℝ}(hr:0<r)
    {z:E₂}(hz:z∈closedBall (microscopicEuclidean (r/2,0)) (r/4)):
    r/4≤z 0 ∧ z 0≤3*r/4 ∧ ‖z‖≤r:=by
  let c:=microscopicEuclidean (r/2,0)
  have hc:c 0=r/2:=rfl
  have hcn:‖c‖≤r/2:=by
    simpa [abs_of_pos (half_pos hr),c] using microscopicEuclidean_norm_le ((r/2,0):OrbitPlane)
  have H:‖z-c‖≤r/4:=by
    simpa only [mem_closedBall,dist_eq_norm,c] using hz
  have h0:=microscopic_coordinate_abs_le (z-c) 0
  change |z 0-c 0|≤‖z-c‖ at h0
  rw [hc] at h0
  have hz0:=abs_le.mp (h0.trans H)
  refine ⟨by linarith [hz0.1],by linarith [hz0.2],?_⟩
  have htri:=norm_add_le (z-c) c
  rw [sub_add_cancel] at htri
  linarith

/-- Uniform log-density reference mean comparison, with actual area
measure on the reference disk inside the normalized half-disk.
The same local cubic moment and true positive reflected profiles
are required. -/
theorem oddDensity_boundary_log_mean_comparison_concentric {M:ℝ}(hM:0≤M):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiffOn ℝ ∞ f (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→f (-x,y)= -f (x,y))→
      ContDiffOn ℝ ∞ V (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^(3:ℝ))≤M→
      ∀s:ℝ,0<s→s≤r/4→
      let c:=microscopicEuclidean (r/2,0)
      let a:=orbD 0 f (0,0)
      let g:=fun z:E₂=>Real.log (f (euclideanPlane z))
      IntegrableOn g (ball c s) ∧
      |diskMean g c s-Real.log (r*a)|≤Real.log 2048:=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_normal_comparison_local_all hM
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hpos hedge hEq hV hMom s hs hsR
  dsimp only
  let c:=microscopicEuclidean (r/2,0)
  let a:=orbD 0 f (0,0)
  let g:=fun z:E₂=>Real.log (f (euclideanPlane z))
  have h0:microscopicEuclidean (0,0)∈ball (0:E₂) 1:=by
    apply mem_ball_zero_iff.mpr
    have H0:=microscopicEuclidean_norm_le ((0,0):OrbitPlane)
    norm_num at H0
    rw [H0,norm_zero]
    norm_num
  have ha:0<a:=hedge 0 h0
  have hra:0<r*a:=mul_pos hr ha
  have hgeo(z:E₂)(hz:z∈closedBall c s):=boundaryReferenceDisk_geometry hr (closedBall_subset_closedBall hsR hz)
  have hb(z:E₂)(hz:z∈closedBall c s):
      microscopicEuclidean (euclideanPlane z)∈ball (0:E₂) 1:=by
    rw [microscopicEuclidean_leftInv]
    exact mem_ball_zero_iff.mpr ((hgeo z hz).2.2.trans_lt (hr1.trans_lt (by norm_num)))
  have hfpos(z:E₂)(hz:z∈closedBall c s):0<f (euclideanPlane z):=
    hpos _ (by change 0<z 0;linarith [(hgeo z hz).1]) (hb z hz)
  have hpt(z:E₂)(hz:z∈closedBall c s):
      Real.log (r*a)-Real.log 2048≤g z ∧ g z≤Real.log (r*a)+Real.log 2048:=by
    have hG:=hgeo z hz
    have hz0:0<z 0:=by linarith [hG.1]
    have hb':microscopicEuclidean (euclideanPlane z)∈closedBall (0:E₂) r:=by
      rw [microscopicEuclidean_leftInv]
      exact mem_closedBall_zero_iff.mpr hG.2.2
    have K:=H f V fs fo Vs Ve hpos hedge hEq hV hMom (euclideanPlane z) hz0 hb'
    change z 0*a/512≤f (euclideanPlane z) ∧ f (euclideanPlane z)≤512*z 0*a at K
    have hlo:r*a/2048≤f (euclideanPlane z):=by
      nlinarith only [K.1,mul_le_mul_of_nonneg_right hG.1 ha.le]
    have hhi:f (euclideanPlane z)≤2048*(r*a):=by
      nlinarith only [K.2,mul_le_mul_of_nonneg_right hG.2.1 ha.le,hra]
    constructor
    · rw [←Real.log_div hra.ne' (by norm_num: (2048:ℝ)≠0)]
      exact Real.log_le_log (by positivity) hlo
    · rw [←Real.log_mul hra.ne' (by norm_num: (2048:ℝ)≠0)]
      exact Real.log_le_log (hfpos z hz) (by simpa [mul_comm] using hhi)
  have hcont:ContinuousOn (fun z:E₂=>f (euclideanPlane z)) (closedBall c s):=
    fs.continuousOn.comp euclideanPlane.continuous.continuousOn (fun z hz=>
      ball_subset_ball (by norm_num: (1:ℝ)≤2) (hb z hz))
  have hgc:ContinuousOn g (closedBall c s):=
    hcont.log (fun z hz=>(hfpos z hz).ne')
  have hi:IntegrableOn g (ball c s):=
    (hgc.integrableOn_compact (isCompact_closedBall c s)).mono_set ball_subset_closedBall
  have hμ:0<(volume:Measure E₂).real (ball c s):=by
    rw [plane_ball_real_volume c hs.le]
    positivity
  let m:=(volume:Measure E₂).real (ball c s)
  have hmass (k:ℝ):(∫z in ball c s,k)=m*k:=by
    simp [m,Measure.real, mul_comm,smul_eq_mul]
  have hl:=setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi
    measurableSet_ball (fun z hz=>(hpt z (ball_subset_closedBall hz)).1)
  have hu:=setIntegral_mono_on hi (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball (fun z hz=>(hpt z (ball_subset_closedBall hz)).2)
  rw [hmass] at hl hu
  refine ⟨hi,?_⟩
  change |diskMean g c s-Real.log (r*a)|≤Real.log 2048
  rw [abs_le]
  have hlow:Real.log (r*a)-Real.log 2048≤diskMean g c s:=by
    unfold diskMean
    apply (le_div_iff₀ hμ).2
    simpa [mul_comm,m] using hl
  have hhigh:diskMean g c s≤Real.log (r*a)+Real.log 2048:=by
    unfold diskMean
    apply (div_le_iff₀ hμ).2
    simpa [mul_comm,m] using hu
  exact ⟨by linarith,by linarith⟩


/-- The original reference disk is a special case of the concentric bound. -/
theorem oddDensity_boundary_log_mean_comparison {M:ℝ}(hM:0≤M):
    ∃ r>0,r≤1/8 ∧ ∀ (f V:OrbitPlane→ℝ),
      ContDiffOn ℝ ∞ f (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→f (-x,y)= -f (x,y))→
      ContDiffOn ℝ ∞ V (microscopicEuclidean ⁻¹' ball (0:E₂) 2)→
      (∀x y,microscopicEuclidean (x,y)∈ball (0:E₂) 1→V (-x,y)=V (x,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)→
      (∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))→
      (∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
        conformalLaplacian 1 f p= -(V p*f p))→
      (∀x∈ball (0:E₂) 1,0≤V (euclideanPlane x))→
      (∫ x in ball (0:E₂) 1,|V (euclideanPlane x)|^(3:ℝ))≤M→
      let c:=microscopicEuclidean (r/2,0)
      let a:=orbD 0 f (0,0)
      let g:=fun z:E₂=>Real.log (f (euclideanPlane z))
      IntegrableOn g (ball c (r/4)) ∧
      |diskMean g c (r/4)-Real.log (r*a)|≤Real.log 2048:=by
  obtain ⟨r,hr,hr1,H⟩:=oddDensity_boundary_log_mean_comparison_concentric hM
  refine ⟨r,hr,hr1,?_⟩
  intro f V fs fo Vs Ve hpos hedge hEq hV hMom
  exact H f V fs fo Vs Ve hpos hedge hEq hV hMom (r/4) (by positivity) le_rfl

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
