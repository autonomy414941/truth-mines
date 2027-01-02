module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedQuartics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Derivation of the exact separated conformal Gauss equation -/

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

def sigma (p:OrbitPlane):ℝ:=(Q.radialCoordinate S P p.1)^2+(Q.polarCoordinate S P p.2)^2

theorem sigma_smooth:ContDiff ℝ ∞ (Q.sigma S P):=
  (((Q.radial_smooth S P).comp contDiff_fst).pow 2).add
    (((Q.polar_smooth S P).comp contDiff_snd).pow 2)

theorem conformal_gradient {C:ℝ}(hc:0<C)
    (he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p)
    (p:OrbitPlane)(hp:p∈Exterior):
    orbD 0 S.a p=Q.radialCoordinate S P p.1*deriv (Q.radialCoordinate S P) p.1/Q.sigma S P p ∧
    orbD 1 S.a p=Q.polarCoordinate S P p.2*deriv (Q.polarCoordinate S P) p.2/Q.sigma S P p:=by
  let r:=fun p:OrbitPlane=>Q.radialCoordinate S P p.1
  let s:=fun p:OrbitPlane=>Q.polarCoordinate S P p.2
  have rs:ContDiff ℝ ∞ r:=(Q.radial_smooth S P).comp contDiff_fst
  have ss:ContDiff ℝ ∞ s:=(Q.polar_smooth S P).comp contDiff_snd
  have e:(fun q=>Real.exp (2*S.a q))=ᶠ[𝓝 p] fun q=>C*Q.sigma S P q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using
      he q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
  have sd(i:OrbitSlot):orbD i (Q.sigma S P) p=2*r p*orbD i r p+2*s p*orbD i s p:=by
    change orbD i (fun p=>r p^2+s p^2) p=_
    rw [orbD_add (rs.pow 2) (ss.pow 2),orbD_pow rs 2,orbD_pow ss 2]
    norm_num
  have grad(i:OrbitSlot):C*Q.sigma S P p*2*orbD i S.a p=
      C*(2*r p*orbD i r p+2*s p*orbD i s p):=by
    have z:orbD i (fun q=>Real.exp (2*S.a q)) p=orbD i (fun q=>C*Q.sigma S P q) p:=
      congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis i)) e.fderiv_eq
    rw [orbD_exp (contDiff_const.mul S.a_smooth),
      orbD_mul contDiff_const S.a_smooth,orbD_mul contDiff_const (Q.sigma_smooth S P),sd] at z
    have z0(k:ℝ):orbD i (fun _=>k) p=0:=by simp [orbD]
    rw [z0,z0,he p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩] at z
    linear_combination z
  have sig0:Q.sigma S P p≠0:=by
    intro z
    have v:=he p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [z,mul_zero] at v
    exact (Real.exp_pos _).ne' v
  obtain ⟨rx,ry⟩:=derivatives_first ((Q.radial_smooth S P).differentiable (by simp) p.1)
  obtain ⟨px,py⟩:=derivatives_second ((Q.polar_smooth S P).differentiable (by simp) p.2)
  change orbD 0 r p=deriv (Q.radialCoordinate S P) p.1 at rx
  change orbD 1 r p=0 at ry
  change orbD 0 s p=0 at px
  change orbD 1 s p=deriv (Q.polarCoordinate S P) p.2 at py
  constructor
  · have z:=grad 0
    rw [rx,px,mul_zero,add_zero] at z
    apply (eq_div_iff sig0).2
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num: (2:ℝ)≠0) hc.ne')
    change _=2*C*(r p*deriv (Q.radialCoordinate S P) p.1)
    linear_combination z
  · have z:=grad 1
    rw [ry,py,mul_zero,zero_add] at z
    apply (eq_div_iff sig0).2
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num: (2:ℝ)≠0) hc.ne')
    change _=2*C*(s p*deriv (Q.polarCoordinate S P) p.2)
    linear_combination z

theorem radial_rate (x:ℝ):deriv (Q.radialCoordinate S P) x=S.μ*Q.Rx S P x:=by
  unfold Rx
  field_simp [S.μ_pos.ne']

theorem radial_second_rate (x:ℝ):deriv (deriv (Q.radialCoordinate S P)) x=S.μ^2*Q.Rxx S P x:=by
  have eq:deriv (Q.radialCoordinate S P)=fun x=>S.μ*Q.Rx S P x:=funext (Q.radial_rate S P)
  rw [eq,(((Q.Rx_smooth S P).differentiable (by simp) x).hasDerivAt.const_mul S.μ).deriv]
  unfold Rxx
  field_simp [S.μ_pos.ne']

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
