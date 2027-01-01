/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSignedDensitySource
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicAnalytic
import Mathlib.Tactic

/-! # Native harmonic classification inputs on the expanded cylinder

A harmonic function on the true expanded angular domain extends
smoothly by an angular cutoff which is identically one throughout
the principal strip. The normalized first sine derivative is the
actual compact angular moment of the time partial derivative.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff Laplacian Interval
open InnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerAngularCutoff (θ:ℝ):ℝ:=
  Real.smoothTransition (θ+1)*Real.smoothTransition (Real.pi/2+1-θ)

theorem nativeCornerAngularCutoff_smooth:ContDiff ℝ ∞ nativeCornerAngularCutoff:=by
  unfold nativeCornerAngularCutoff
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem nativeCornerAngularCutoff_one {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2)):
    nativeCornerAngularCutoff θ=1:=by
  unfold nativeCornerAngularCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [hθ.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hθ.2]),one_mul]

theorem nativeCornerAngularCutoff_zero_low {θ:ℝ}(hθ:θ≤ -1):
    nativeCornerAngularCutoff θ=0:=by
  unfold nativeCornerAngularCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

theorem nativeCornerAngularCutoff_zero_high {θ:ℝ}(hθ:Real.pi/2+1≤θ):
    nativeCornerAngularCutoff θ=0:=by
  unfold nativeCornerAngularCutoff
  rw [Real.smoothTransition.zero_of_nonpos (show Real.pi/2+1-θ≤0 by linarith),mul_zero]

def nativeCornerHarmonicCutoff (v:E₂→ℝ)(p:OrbitPlane):ℝ:=
  nativeCornerAngularCutoff p.2*v (microscopicEuclidean p)

theorem nativeCornerHarmonicCutoff_eq (v:E₂→ℝ)(p:OrbitPlane)
    (hp:p.2∈Icc 0 (Real.pi/2)):
    nativeCornerHarmonicCutoff v p=v (microscopicEuclidean p):=by
  unfold nativeCornerHarmonicCutoff
  rw [nativeCornerAngularCutoff_one hp,one_mul]

/-- The global smooth extension agrees with the true harmonic
function throughout the principal strip; its global smoothness
does not require any regularity of v outside the expanded domain. -/
theorem nativeCornerHarmonicCutoff_smooth {v:E₂→ℝ}
    (hv:HarmonicOnNhd v (nativeCornerStrip (-(Real.pi/2)) Real.pi)):
    ContDiff ℝ ∞ (nativeCornerHarmonicCutoff v):=by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp:p.2∈Ioo (-(Real.pi/2)) Real.pi
  · have hmem:microscopicEuclidean p∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=hp
    have hV:ContDiffAt ℝ ∞ v (microscopicEuclidean p):=(plane_harmonicAt_analyticAt (hv _ hmem)).contDiffAt
    exact ((nativeCornerAngularCutoff_smooth.comp contDiff_snd).contDiffAt).mul
      (hV.comp p microscopicEuclidean_smooth.contDiffAt)
  · have hp':p.2≤ -(Real.pi/2) ∨ Real.pi≤p.2:=by
      by_cases hlo:p.2≤ -(Real.pi/2)
      · exact Or.inl hlo
      · exact Or.inr (le_of_not_gt (fun h=>hp ⟨lt_of_not_ge hlo,h⟩))
    have he:nativeCornerHarmonicCutoff v=ᶠ[𝓝 p] fun _:OrbitPlane=>0:=by
      rcases hp' with hp|hp
      · have H:p.2< -1:=by linarith [Real.pi_gt_three]
        filter_upwards [(continuous_snd.continuousAt.tendsto.eventually (Iio_mem_nhds H))] with q hq
        unfold nativeCornerHarmonicCutoff
        rw [nativeCornerAngularCutoff_zero_low hq.le,zero_mul]
      · have H:Real.pi/2+1<p.2:=by linarith [Real.pi_gt_three]
        filter_upwards [(continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds H))] with q hq
        unfold nativeCornerHarmonicCutoff
        rw [nativeCornerAngularCutoff_zero_high hq.le,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem nativeCornerHarmonicCutoff_laplacian_zero {v:E₂→ℝ}
    (hv:HarmonicOnNhd v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    {p:OrbitPlane}(hp:p.2∈Ioo 0 (Real.pi/2)):
    conformalLaplacian 1 (nativeCornerHarmonicCutoff v) p=0:=by
  let F:=nativeCornerHarmonicCutoff v
  let x:=microscopicEuclidean p
  have hV:x∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    change -(Real.pi/2)<p.2 ∧ p.2<Real.pi
    exact ⟨by linarith [hp.1,Real.pi_pos],by linarith [hp.2,Real.pi_pos]⟩
  have hx:x 1∈Ioo 0 (Real.pi/2):=hp
  have hU:IsOpen (nativeCornerStrip 0 (Real.pi/2)):=nativeCornerStrip_open _ _
  have he:F∘euclideanPlane=ᶠ[𝓝 x] v:=by
    filter_upwards [hU.mem_nhds hx] with y hy
    change nativeCornerHarmonicCutoff v (euclideanPlane y)=v y
    have HY:(euclideanPlane y).2∈Ioo 0 (Real.pi/2):=hy
    rw [nativeCornerHarmonicCutoff_eq v _ (Ioo_subset_Icc_self HY),microscopicEuclidean_leftInv]
  have H:=cornerPacked_laplacian (nativeCornerHarmonicCutoff_smooth hv).contDiffAt
    (z:=x)
  change Laplacian.laplacian (F∘euclideanPlane) x=conformalLaplacian 1 F (euclideanPlane x) at H
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,(hv x hV).2.eq_of_nhds,
    microscopicEuclidean_plane] at H
  exact H.symm

/-- The normalized compact angular moment derivative is exactly the
time partial of the actual normalized Euclidean density. -/
theorem nativeCornerD0NormalizedDensity_center_derivative_integral (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0 t:ℝ):
    (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,
      partialDeriv 0 (nativeCornerD0NormalizedDensity S T left north r0 t)
        (microscopicEuclidean (0,θ))*Real.sin (2*θ))=
      deriv (nativeCornerDensityMoment S T left north r0) t/nativeCornerDensityMoment S T left north r0 t:=by
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  let f:=q∘microscopicEuclidean
  have hq:ContDiff ℝ ∞ q:=nativeCornerD0NormalizedDensity_smooth S T left north r0 t
  have hs:ContDiff ℝ ∞ f:=hq.comp microscopicEuclidean_smooth
  have hF:Continuous (fun p:OrbitPlane=>f p*Real.sin (2*p.2)):=
    hs.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have hD:Continuous (fun p:OrbitPlane=>orbD 0 f p*Real.sin (2*p.2)):=
    (orbD_smooth hs 0).continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have H:=compactInterval_deriv (U:=univ) isOpen_univ (mem_univ (0:ℝ))
    (by positivity:0≤Real.pi/2) hF.continuousOn hD.continuousOn
    (fun y _ θ _=>(sliceX_hasDeriv hs y θ).mul_const (Real.sin (2*θ)))
  have H':HasDerivAt (fun s=>(4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,
      q (microscopicEuclidean (s,θ))*Real.sin (2*θ)))
      ((4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,orbD 0 f (0,θ)*Real.sin (2*θ))) 0:=H.const_mul _
  have hEq:(fun θ:ℝ=>orbD 0 f (0,θ)*Real.sin (2*θ))=
      fun θ=>partialDeriv 0 q (microscopicEuclidean (0,θ))*Real.sin (2*θ):=by
    funext θ
    rw [show f=q∘microscopicEuclidean from rfl,
      retainedPacked_orbD_at (hq.differentiable (by simp) _) 0]
  rw [hEq] at H'
  exact H'.unique (nativeCornerD0NormalizedDensity_center_moment_derivative S T left north r0 t)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
