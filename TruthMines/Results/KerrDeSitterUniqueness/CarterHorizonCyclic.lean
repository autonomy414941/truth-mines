module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterMetricPullback
import Mathlib.Tactic

/-! # Genuine horizon values of the principal polarization -/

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

theorem closed_principal_gradients (ht:Q.cT.im=0)(hp:Q.cP.im=0):
    ∀p∈closedOrbitRect2,Q.X S P p=(Q.Rx S P p.1:ℂ)∧Q.Y S P p=Complex.I*(Q.Py S P p.2:ℂ):=by
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have ss:Exterior⊆closedOrbitRect2:=cl ▸ subset_closure
  obtain ⟨xc,yc⟩:=Q.continuous_gradients S P
  have e1:EqOn (Q.X S P) (fun p=>(Q.Rx S P p.1:ℂ)) Exterior:=
    fun p h=>(Q.separated_gradients S P ht hp h).1
  have e2:EqOn (Q.Y S P) (fun p=>Complex.I*(Q.Py S P p.2:ℂ)) Exterior:=
    fun p h=>(Q.separated_gradients S P ht hp h).2
  have rc:Continuous (fun p:OrbitPlane=>(Q.Rx S P p.1:ℂ)):=
    Complex.continuous_ofReal.comp ((Q.Rx_smooth S P).continuous.comp continuous_fst)
  have pc:Continuous (fun p:OrbitPlane=>Complex.I*(Q.Py S P p.2:ℂ)):=
    continuous_const.mul (Complex.continuous_ofReal.comp ((Q.Py_smooth S P).continuous.comp continuous_snd))
  have e1':=e1.of_subset_closure xc rc.continuousOn ss (cl ▸ subset_rfl)
  have e2':=e2.of_subset_closure yc pc.continuousOn ss (cl ▸ subset_rfl)
  exact fun p h=>⟨e1' h,e2' h⟩

theorem horizon_polar_rate (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    {x:ℝ}(hx:x=0∨x=Real.pi){y:ℝ}(hy:y∈Icc 0 Real.pi):
    Q.Py S P y= -(Q.cP.re+S.drag (x,0)*Q.cT.re)*horizonDensity S x y:=by
  have xc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have hs:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  have e:=(Q.closed_principal_gradients S P ht hp (x,y) ⟨xc,hy⟩).2
  rw [(Q.horizon_gradient S P (x,y) ⟨xc,hy⟩ hs).2] at e
  have eq:=congrArg Complex.im e
  unfold cyclic at eq
  rw [horizon_shift_constant S hx hy] at eq
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,ht,hp,zero_mul,mul_zero,one_mul,
    zero_add,add_zero,sub_zero,zero_sub] at eq
  unfold horizonDensity
  linear_combination -eq

theorem horizon_cyclic_area (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0){x:ℝ}(hx:x=0∨x=Real.pi):
    (Q.cP.re+S.drag (x,0)*Q.cT.re)*areaCoord S x Real.pi=2*Q.polarCoordinate S P 0:=by
  have xc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have e:=Q.horizon_line S P hx zπ
  rw [Q.real_separated_on_boundary S P ht hp (x,Real.pi) ⟨xc,zπ⟩,
    Q.real_separated_on_boundary S P ht hp (x,0) ⟨xc,z0⟩,(Q.polar_endpoint_orientation S P hD ht hp hJ).1] at e
  have w:=congrArg Complex.im e
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    ht,hp,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero,zero_sub] at w
  linear_combination w

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
