module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RodConstraintComparison
import Mathlib.Tactic

/-! # Comparing the logarithmic constraint to the vacuum orbit equations

The endpoint constraint and its first variation use native orbit-plane
derivatives of the original potentials. In particular neither the sign of
the initial variation nor its differential equation is postulated. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian


/-- The conformal equations for the conformal factor and axial norm impose
the *value* of the constraint at each endpoint; these are not equations on
any derivative in the interpolation variable. -/
theorem endpoint_constraint {Λ μ : ℝ} {U V a Y : OrbitPlane→ℝ} {p : OrbitPlane}
    (hv : ContDiffAt ℝ 2 V p) (ha : ContDiffAt ℝ 2 a p) (un : U p≠0) (vp : 0<V p)
    (eA : conformalEqA μ U V a Y p=0) (eV : conformalEqV μ Λ U V a Y p=0) :
    2*conformalLaplacian μ (logArea V a) p+logTerms Λ μ (logArea V a p) (logAxial V) Y p=0 := by
  have e:=conformal_routhian_u_free_pde μ Λ hv ha un vp (Y:=Y)
  rw [eA,eV] at e
  change 2*conformalLaplacian μ (logArea V a) p+2*Λ*Real.exp (2*logArea V a p-logAxial V p)+
    1/2*(conformalDot μ (logAxial V) (logAxial V) p+Real.exp (-(2*logAxial V p))*conformalDot μ Y Y p)=_ at e
  simp only [mul_zero,add_zero] at e
  unfold logTerms
  rw [neg_mul]
  linarith

theorem physical_rate {Λ μ : ℝ} {V a Y dk v z : OrbitPlane→ℝ} {p : OrbitPlane}
    (hv : DifferentiableAt ℝ V p) (vp : 0<V p) :
    logRate Λ μ (logArea V a p) (dk p) (conformalLaplacian μ dk p) (logAxial V) Y v z p =
      routhianFirstVarResidual μ Λ V a Y dk v z p := by
  have hn:=vp.ne'
  have hu : DifferentiableAt ℝ (logAxial V) p := (hv.log hn).const_mul 2
  have dx : dxConformal (logAxial V) p=2*(dxConformal V p/V p) := by
    rw [←(slice_time hu).deriv]
    exact (((slice_time hv).log hn).const_mul 2).deriv
  have dy : dyConformal (logAxial V) p=2*(dyConformal V p/V p) := by
    rw [←(slice_space hu).deriv]
    exact (((slice_space hv).log hn).const_mul 2).deriv
  have E : Real.exp (-2*logAxial V p)=1/(V p)^4 := by
    rw [show -2*logAxial V p= -(4*Real.log (V p)) by unfold logAxial; ring,
      Real.exp_neg,←show Real.log ((V p)^4)=4*Real.log (V p) by simp,Real.exp_log (pow_pos vp 4)]
    simp
  have A : 2*logArea V a p-logAxial V p=2*a p := by unfold logArea logAxial; ring
  unfold logRate routhianFirstVarResidual conformalDot
  rw [A,E,dx,dy]
  field_simp [hn]
  ring

/-- Linearity of the genuine second-order endpoint term, with all spatial
regularity hypotheses displayed. -/
theorem laplacian_add {μ : ℝ} {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    conformalLaplacian μ (fun q => f q+g q) p=conformalLaplacian μ f p+conformalLaplacian μ g p := by
  have add2 (v : OrbitPlane) :
      directional v (directional v (fun q => f q+g q)) p =
      directional v (directional v f) p+directional v (directional v g) p := by
    have same : directional v (fun q => f q+g q) =ᶠ[𝓝 p] fun q => directional v f q+directional v g q := by
      filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with q F G
      exact directional_add_real v (F.differentiableAt (by norm_num)) (G.differentiableAt (by norm_num))
    rw [directional_congr v same,directional_add_real v
      ((directional_contDiffAt (n:=1) v hf).differentiableAt (by norm_num))
      ((directional_contDiffAt (n:=1) v hg).differentiableAt (by norm_num))]
  simp only [conformalLaplacian,dxConformal,dyConformal,add2]
  ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
