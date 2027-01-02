module

public import TruthMines.Results.KerrDeSitterUniqueness.RealPrincipalSeparation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Smooth separated coordinate derivatives and conformal factor

The actual radial and polar representatives are smooth, and their
coordinate derivatives identify the two chiral factors. The true
Weyl modulus forces the Carter denominator r²+p². -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem radial_smooth:ContDiff ℝ ∞ (Q.radialCoordinate S P):=by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x=>(Q.radial_derivative S P x).differentiableAt,?_⟩
  have h:deriv (Q.radialCoordinate S P)=fun x=>S.μ*Q.cT.re*Real.exp (S.a (x,0))*S.U (x,0):=
    funext fun x=>(Q.radial_derivative S P x).deriv
  rw [h]
  exact ((contDiff_const.mul
    (Real.contDiff_exp.comp (S.a_smooth.comp (contDiff_id.prodMk contDiff_const)))).mul
      ((U_smooth S).comp (contDiff_id.prodMk contDiff_const)))

theorem polar_smooth:ContDiff ℝ ∞ (Q.polarCoordinate S P):=by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun y=>(Q.polar_derivative S P y).differentiableAt,?_⟩
  have h:deriv (Q.polarCoordinate S P)=fun y=>-(Q.cP.re+S.drag (0,0)*Q.cT.re)*horizonDensity S 0 y:=
    funext fun y=>(Q.polar_derivative S P y).deriv
  rw [h]
  exact contDiff_const.mul ((Real.contDiff_exp.comp (S.a_smooth.comp (contDiff_const.prodMk contDiff_id))).mul
    ((V_smooth S).comp (contDiff_const.prodMk contDiff_id)))

def Rx (x:ℝ):ℝ:=S.μ⁻¹*deriv (Q.radialCoordinate S P) x
def Py (y:ℝ):ℝ:=deriv (Q.polarCoordinate S P) y

theorem Rx_formula (x:ℝ):Q.Rx S P x=Q.cT.re*Real.exp (S.a (x,0))*S.U (x,0):=by
  unfold Rx
  rw [(Q.radial_derivative S P x).deriv]
  field_simp [S.μ_pos.ne']

theorem Py_formula (y:ℝ):Q.Py S P y=-(Q.cP.re+S.drag (0,0)*Q.cT.re)*horizonDensity S 0 y:=
  (Q.polar_derivative S P y).deriv

theorem Rx_smooth:ContDiff ℝ ∞ (Q.Rx S P):=
  contDiff_const.mul (contDiff_infty_iff_deriv.mp (Q.radial_smooth S P)).2

theorem Py_smooth:ContDiff ℝ ∞ (Q.Py S P):=
  (contDiff_infty_iff_deriv.mp (Q.polar_smooth S P)).2

theorem Rx_ne (hc:Q.cT.re≠0){x:ℝ}(hx:x∈Ioo 0 Real.pi):Q.Rx S P x≠0:=by
  rw [Q.Rx_formula S P]
  exact mul_ne_zero (mul_ne_zero hc (Real.exp_pos _).ne')
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S _)).ne'

theorem Py_ne (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)(hJ:P.J≠0)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0){y:ℝ}(hy:y∈Ioo 0 Real.pi):Q.Py S P y≠0:=by
  have c:Q.cP.re+S.drag (0,0)*Q.cT.re≠0:=by
    intro z
    have cz:Q.cP+(S.drag (0,0):ℂ)*Q.cT=0:=by
      apply Complex.ext
      · simpa only [Complex.add_re,Complex.re_ofReal_mul,Complex.zero_re] using z
      · simp [Complex.add_im,Complex.im_ofReal_mul,ht,hp]
    have e:=Q.horizon_line S P (x:=0) (y:=Real.pi) (Or.inl rfl) ⟨Real.pi_pos.le,le_rfl⟩
    rw [cz,mul_zero,zero_mul] at e
    have m:=(Q.horizon_moment_evaluation S P hD (x:=0) (Or.inl rfl)).2
    rw [sub_eq_zero.mp e,sub_self,mul_zero,zero_div] at m
    have m0:=congrArg Complex.im m
    simp only [Complex.zero_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,one_mul,zero_add] at m0
    exact hJ (by linarith)
  rw [Q.Py_formula S P]
  exact mul_ne_zero (neg_ne_zero.mpr c)
    (mul_pos (Real.exp_pos _) (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _))).ne'

theorem separated_on_exterior (ht:Q.cT.im=0)(hp:Q.cP.im=0){q:OrbitPlane}(hq:q∈Exterior):
    Q.phi q=(Q.radialCoordinate S P q.1:ℂ)+Complex.I*(Q.polarCoordinate S P q.2:ℂ):=by
  rw [←Q.boundaryPhi_eq S P hq]
  exact Q.real_separated_on_boundary S P ht hp q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩

theorem separated_gradients (ht:Q.cT.im=0)(hp:Q.cP.im=0){q:OrbitPlane}(hq:q∈Exterior):
    Q.X S P q=(Q.Rx S P q.1:ℂ)∧Q.Y S P q=Complex.I*(Q.Py S P q.2:ℂ):=by
  rcases q with ⟨x,y⟩
  have eX:(fun t=>(Q.radialCoordinate S P t:ℂ)+Complex.I*(Q.polarCoordinate S P y:ℂ))=ᶠ[𝓝 x]
      fun t=>Q.phi (t,y):=by
    filter_upwards [Ioo_mem_nhds hq.1.1 hq.1.2] with t h using
      (Q.separated_on_exterior S P ht hp (q:=(t,y)) ⟨h,hq.2⟩).symm
  have eY:(fun t=>(Q.radialCoordinate S P x:ℂ)+Complex.I*(Q.polarCoordinate S P t:ℂ))=ᶠ[𝓝 y]
      fun t=>Q.phi (x,t):=by
    filter_upwards [Ioo_mem_nhds hq.2.1 hq.2.2] with t h using
      (Q.separated_on_exterior S P ht hp (q:=(x,t)) ⟨hq.1,h⟩).symm
  have dX:HasDerivAt (fun t=>Q.phi (t,y)) ((deriv (Q.radialCoordinate S P) x:ℝ):ℂ) x:=
    (Q.radial_smooth S P |>.differentiable (by simp) x |>.hasDerivAt.ofReal_comp.add_const
      (Complex.I*(Q.polarCoordinate S P y:ℂ))).congr_of_eventuallyEq eX.symm
  have dY:HasDerivAt (fun t=>Q.phi (x,t)) (Complex.I*(Q.Py S P y:ℂ)) y:=
    ((((Q.polar_smooth S P).differentiable (by simp) y).hasDerivAt.ofReal_comp.const_mul Complex.I).const_add
      (Q.radialCoordinate S P x:ℂ)).congr_of_eventuallyEq eY.symm
  have hX:=(Q.sliceX S P x y hq).unique dX
  have hY:=(Q.sliceY S P x y hq).unique dY
  refine ⟨?_,hY⟩
  unfold Rx
  push_cast
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr S.μ_pos.ne')
  rw [hX]
  field_simp [Complex.ofReal_ne_zero.mpr S.μ_pos.ne']

theorem chiral_coordinates (ht:Q.cT.im=0)(hp:Q.cP.im=0){q:OrbitPlane}(hq:q∈Exterior):
    dzConformal S.μ Q.phi q=((Q.Rx S P q.1:ℂ)+(Q.Py S P q.2:ℂ))/2 ∧
    dbarConformal S.μ Q.phi q=((Q.Rx S P q.1:ℂ)-(Q.Py S P q.2:ℂ))/2:=by
  obtain ⟨ex,ey⟩:=Q.separated_gradients S P ht hp hq
  obtain ⟨z,b⟩:=Q.principal_chiral S P q hq
  unfold X at ex
  unfold Y at ey
  constructor
  · rw [z]
    linear_combination (norm := ring_nf) (ex-Complex.I*ey)/2 <;> rw [Complex.I_sq] <;> ring
  · rw [b]
    linear_combination (norm := ring_nf) (ex+Complex.I*ey)/2 <;> rw [Complex.I_sq] <;> ring

theorem conformal_denominator (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0):
    ∃C:ℝ,0<C∧∀q∈closedOrbitRect2,Real.exp (2*S.a q)=
      C*((Q.radialCoordinate S P q.1)^2+(Q.polarCoordinate S P q.2)^2):=by
  obtain ⟨k,hk,m⟩:=Q.boundaryPhi_norm S P hD
  let q0:OrbitPlane:=(0,0)
  have h0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have qh:q0∈closedOrbitRect2:=⟨h0,h0⟩
  let C:=Real.exp (2*S.a q0)/Complex.normSq (Q.boundaryPhi S P q0)
  have n0:0<Complex.normSq (Q.boundaryPhi S P q0):=
    (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun z=>Q.boundaryPhi_ne S P hD qh (Complex.normSq_eq_zero.mp z))))
  have C0:0<C:=div_pos (Real.exp_pos _) n0
  have expCube(q:OrbitPlane):Real.exp (6*S.a q)=(Real.exp (2*S.a q))^3:=by
    rw [←Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have ck:C^3=k:=by
    have z:=m q0 qh
    rw [expCube] at z
    unfold C
    field_simp [n0.ne']
    exact z.symm.trans (mul_comm _ _)
  refine ⟨C,C0,?_⟩
  intro q hq
  have z:=m q hq
  rw [expCube,←ck,←mul_pow] at z
  have n:0≤C*Complex.normSq (Q.boundaryPhi S P q):=mul_nonneg C0.le (Complex.normSq_nonneg _)
  have h:C*Complex.normSq (Q.boundaryPhi S P q)=Real.exp (2*S.a q):=
    (pow_left_inj₀ n (Real.exp_pos _).le (by decide : 3≠0)).mp z
  rw [Q.real_separated_on_boundary S P ht hp q hq,Complex.normSq_apply] at h
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero] at h
  linear_combination -h

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
