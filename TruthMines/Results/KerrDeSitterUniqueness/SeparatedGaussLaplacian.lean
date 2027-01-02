module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedConformalGauss
import Mathlib.Tactic

/-! # The actual conformal Laplacian in separated principal coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem conformal_laplacian_separated {C:ℝ}(hc:0<C)
    (he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p)
    (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ S.a p=
      (((Q.Rx S P p.1)^2+(Q.Py S P p.2)^2+
        Q.radialCoordinate S P p.1*Q.Rxx S P p.1+Q.polarCoordinate S P p.2*Q.Pyy S P p.2)*
        Q.sigma S P p-2*((Q.radialCoordinate S P p.1)^2*(Q.Rx S P p.1)^2+
          (Q.polarCoordinate S P p.2)^2*(Q.Py S P p.2)^2))/(Q.sigma S P p)^2:=by
  let r:=fun p:OrbitPlane=>Q.radialCoordinate S P p.1
  let s:=fun p:OrbitPlane=>Q.polarCoordinate S P p.2
  let r1:=fun p:OrbitPlane=>deriv (Q.radialCoordinate S P) p.1
  let s1:=fun p:OrbitPlane=>deriv (Q.polarCoordinate S P) p.2
  have rs:ContDiff ℝ ∞ r:=(Q.radial_smooth S P).comp contDiff_fst
  have ss:ContDiff ℝ ∞ s:=(Q.polar_smooth S P).comp contDiff_snd
  have r1s:ContDiff ℝ ∞ r1:=((contDiff_infty_iff_deriv.mp (Q.radial_smooth S P)).2).comp contDiff_fst
  have s1s:ContDiff ℝ ∞ s1:=((contDiff_infty_iff_deriv.mp (Q.polar_smooth S P)).2).comp contDiff_snd
  have ex:orbD 0 S.a=ᶠ[𝓝 p] fun q=>r q*r1 q/Q.sigma S P q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using
      (Q.conformal_gradient S P hc he q hq).1
  have ey:orbD 1 S.a=ᶠ[𝓝 p] fun q=>s q*s1 q/Q.sigma S P q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using
      (Q.conformal_gradient S P hc he q hq).2
  have dx:orbDD 0 0 S.a p=orbD 0 (fun q=>r q*r1 q/Q.sigma S P q) p:=
    congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 0)) ex.fderiv_eq
  have dy:orbDD 1 1 S.a p=orbD 1 (fun q=>s q*s1 q/Q.sigma S P q) p:=
    congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 1)) ey.fderiv_eq
  have sig0:Q.sigma S P p≠0:=by
    intro z
    have v:=he p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [z,mul_zero] at v
    exact (Real.exp_pos _).ne' v
  have sd(i:OrbitSlot):orbD i (Q.sigma S P) p=2*r p*orbD i r p+2*s p*orbD i s p:=by
    change orbD i (fun p=>r p^2+s p^2) p=_
    rw [orbD_add (rs.pow 2) (ss.pow 2),orbD_pow rs 2,orbD_pow ss 2]
    norm_num
  have r0:orbD 0 r p=r1 p:=(derivatives_first ((Q.radial_smooth S P).differentiable (by simp) p.1)).1
  have ry:orbD 1 r p=0:=(derivatives_first ((Q.radial_smooth S P).differentiable (by simp) p.1)).2
  have sx:orbD 0 s p=0:=(derivatives_second ((Q.polar_smooth S P).differentiable (by simp) p.2)).1
  have sy:orbD 1 s p=s1 p:=(derivatives_second ((Q.polar_smooth S P).differentiable (by simp) p.2)).2
  have r2:orbD 0 r1 p=deriv (deriv (Q.radialCoordinate S P)) p.1:=
    (derivatives_first ((contDiff_infty_iff_deriv.mp (Q.radial_smooth S P)).2.differentiable (by simp) p.1)).1
  have s2:orbD 1 s1 p=deriv (deriv (Q.polarCoordinate S P)) p.2:=
    (derivatives_second ((contDiff_infty_iff_deriv.mp (Q.polar_smooth S P)).2.differentiable (by simp) p.2)).2
  change S.μ⁻¹^2*orbDD 0 0 S.a p+orbDD 1 1 S.a p=_
  rw [dx,dy,orbD_div_at ((rs.mul r1s).differentiable (by simp) p) ((Q.sigma_smooth S P).differentiable (by simp) p) sig0,
    orbD_div_at ((ss.mul s1s).differentiable (by simp) p) ((Q.sigma_smooth S P).differentiable (by simp) p) sig0,
    orbD_mul rs r1s,orbD_mul ss s1s,sd 0,sd 1,r0,r2,ry,sx,sy,s2]
  unfold r s r1 s1
  rw [Q.radial_rate S P,Q.radial_second_rate S P]
  unfold Pyy Py
  field_simp [sig0,S.μ_pos.ne']
  ring

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
