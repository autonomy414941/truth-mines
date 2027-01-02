/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupAffine
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling

/-! # Actual scale changes at a reflected edge

The native Euclidean and product-coordinate derivatives agree locally.
Disk means transform by the true affine map, and the cubic potential
moment has the exact two-dimensional scaling factor.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem retainedPacked_orbD_at {f : E₂ → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f (microscopicEuclidean p)) (i : Fin 2) :
    orbD i (f∘microscopicEuclidean) p = partialDeriv i f (microscopicEuclidean p) := by
  have hg : DifferentiableAt ℝ (f∘microscopicEuclidean) p :=
    hf.comp p (microscopicEuclidean_smooth.differentiable (by simp) p)
  have hg' : DifferentiableAt ℝ (f∘microscopicEuclidean)
      (euclideanPlane (microscopicEuclidean p)) := by rw [microscopicEuclidean_plane]; exact hg
  have H := plane_partial hg' i
  have E : (f∘microscopicEuclidean)∘euclideanPlane = f := by
    funext z
    simp [Function.comp_def,microscopicEuclidean_leftInv]
  rw [E,microscopicEuclidean_plane] at H
  exact H.symm

theorem retainedPacked_laplacianOn {f : E₂ → ℝ} {U : Set E₂}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {p : OrbitPlane}
    (hp : microscopicEuclidean p ∈ U) :
    conformalLaplacian 1 (f∘microscopicEuclidean) p =
      Laplacian.laplacian f (microscopicEuclidean p) := by
  have hfs := hf.contDiffAt (hU.mem_nhds hp)
  have P (i : Fin 2) :
      orbD i (f∘microscopicEuclidean) =ᶠ[𝓝 p] partialDeriv i f ∘ microscopicEuclidean := by
    filter_upwards [(hU.preimage microscopicEuclidean_smooth.continuous).mem_nhds hp] with q hq
    exact retainedPacked_orbD_at ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)) i
  have PP (i : Fin 2) : orbD i (orbD i (f∘microscopicEuclidean)) p =
      partialDeriv i (partialDeriv i f) (microscopicEuclidean p) := by
    have H : DifferentiableAt ℝ (partialDeriv i f) (microscopicEuclidean p) :=
      ((hfs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    calc
      _ = orbD i (partialDeriv i f∘microscopicEuclidean) p := by
        unfold orbD
        rw [(P i).fderiv_eq]
      _ = _ := retainedPacked_orbD_at H i
  rw [euclidean_laplacian_eq_partial_sum hfs,Fin.sum_univ_two]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘microscopicEuclidean)) p+
    orbD 1 (orbD 1 (f∘microscopicEuclidean)) p = _
  rw [PP 0,PP 1]
  ring

/-- Exact affine coordinates with a centre on the edge x=0. -/
theorem retainedEdgeAffine_coords (y s x t : ℝ) :
    blowupAffine (microscopicEuclidean (0,y)) s (microscopicEuclidean (x,t)) =
      microscopicEuclidean (s*x,s*t+y) := by
  ext i
  fin_cases i <;> simp [blowupAffine,microscopicEuclidean,PiLp.add_apply,PiLp.smul_apply]

/-- An actual disk mean with an arbitrary centre transforms exactly,
as does its radius, under a positive affine dilation. -/
theorem retainedDiskMean_affine (u : E₂ → ℝ) (c z : E₂) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    diskMean (fun x => u (blowupAffine c s x)) z R =
      diskMean u (blowupAffine c s z) (s*R) := by
  rw [← diskMean_affine (fun x=>u (blowupAffine c s x)) z hR,
    ← diskMean_affine u (blowupAffine c s z) (mul_pos hs hR)]
  congr 1
  funext x
  simp only [blowupAffine,smul_add,smul_smul,add_assoc]

/-- The rescaled potential uses the square of the actual length scale. -/
def retainedScaledPotential (Q : E₂ → ℝ) (y h : ℝ) (z : E₂) : ℝ :=
  h^2*Q (blowupAffine (microscopicEuclidean (0,y)) h z)

/-- The exact cubic moment loss after shrinking radius one-half to a unit
disk; the factor is 4⁻³ from the potential and 4 from area. -/
theorem retainedScaledPotential_half_cubic (Q : E₂ → ℝ) (y h : ℝ) :
    (∫ z in ball (0:E₂) 1, |retainedScaledPotential Q y (h/2) z|^(3:ℝ)) =
      (1/16:ℝ)*(∫ z in ball (0:E₂) (1/2), |retainedScaledPotential Q y h z|^3) := by
  let F (z : E₂) := |retainedScaledPotential Q y h z|^3
  have E : (fun z => |retainedScaledPotential Q y (h/2) z|^(3:ℝ)) =
      fun z => (1/64:ℝ)*F ((1/2:ℝ)•z+0) := by
    funext z
    have hpoint : blowupAffine (microscopicEuclidean (0,y)) (h/2) z =
        blowupAffine (microscopicEuclidean (0,y)) h ((1/2:ℝ)•z+0) := by
      simp [blowupAffine,smul_smul,div_eq_mul_inv]
    rw [show |retainedScaledPotential Q y (h/2) z|^(3:ℝ) =
      |retainedScaledPotential Q y (h/2) z|^3 by norm_cast]
    unfold F retainedScaledPotential
    rw [hpoint]
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (h/2)),abs_of_nonneg (sq_nonneg h),mul_pow]
    ring
  rw [E,integral_const_mul,affineDiskIntegral F 0 (R:=1/2) (by norm_num) 1]
  norm_num [F]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
