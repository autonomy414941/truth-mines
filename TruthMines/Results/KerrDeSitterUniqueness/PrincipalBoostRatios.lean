module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalBoostTransport
import Mathlib.Tactic

/-! # Separate the boosted cyclic frame along the actual coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

def halfSinh (p:OrbitPlane):ℝ:=(ep S P p-em S P p)/2
def halfCosh (p:OrbitPlane):ℝ:=(ep S P p+em S P p)/2

theorem boost_hyperbolic_norm (p:OrbitPlane):(halfCosh S P p)^2-(halfSinh S P p)^2=1:=by
  unfold halfCosh halfSinh
  linear_combination boost_exp_product S P p

def sinhRatio (p:OrbitPlane):ℝ:=Real.exp (S.a p)*halfSinh S P p/S.U p
def coshRatio (p:OrbitPlane):ℝ:=Real.exp (S.a p)*halfCosh S P p/S.U p

theorem hyperbolic_boost_derivatives {p:OrbitPlane}(hl:DifferentiableAt ℝ P.lam p):
    DifferentiableAt ℝ (halfSinh S P) p ∧ DifferentiableAt ℝ (halfCosh S P) p ∧
      ∀i:OrbitSlot,
        orbD i (halfSinh S P) p=halfCosh S P p*orbD i P.lam p/2 ∧
        orbD i (halfCosh S P) p=halfSinh S P p*orbD i P.lam p/2:=by
  let D:=fderiv ℝ P.lam p
  have dp:HasFDerivAt (ep S P) (Real.exp (P.lam p/2) • ((1/2:ℝ) • D)) p:=by
    unfold ep
    have d:HasFDerivAt (fun q=>P.lam q/2) ((1/2:ℝ) • D) p:=by
      convert hl.hasFDerivAt.const_mul (1/2:ℝ) using 1
      funext q
      ring
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt p d
  have dm:HasFDerivAt (em S P) (Real.exp (-P.lam p/2) • ((-1/2:ℝ) • D)) p:=by
    unfold em
    have d:HasFDerivAt (fun q=> -P.lam q/2) ((-1/2:ℝ) • D) p:=by
      convert hl.hasFDerivAt.const_mul (-1/2:ℝ) using 1
      funext q
      ring
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt p d
  have ds:HasFDerivAt (halfSinh S P) ((1/2:ℝ) •
      (Real.exp (P.lam p/2) • ((1/2:ℝ) • D)-Real.exp (-P.lam p/2) • ((-1/2:ℝ) • D))) p:=by
    unfold halfSinh
    convert (dp.sub dm).const_mul (1/2:ℝ) using 1
    funext q
    simp only [Pi.sub_apply]
    ring
  have dc:HasFDerivAt (halfCosh S P) ((1/2:ℝ) •
      (Real.exp (P.lam p/2) • ((1/2:ℝ) • D)+Real.exp (-P.lam p/2) • ((-1/2:ℝ) • D))) p:=by
    unfold halfCosh
    convert (dp.add dm).const_mul (1/2:ℝ) using 1
    funext q
    simp only [Pi.add_apply]
    ring
  refine ⟨ds.differentiableAt,dc.differentiableAt,fun i=>?_⟩
  unfold orbD
  rw [ds.fderiv,dc.fderiv]
  simp only [smul_apply,sub_apply,add_apply,smul_eq_mul]
  unfold halfSinh halfCosh ep em D
  constructor <;> ring

namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem separated_boost_ratios (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    {K:ℝ}(hk:0<K)(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=K*Q.sigma S P p)
    (p:OrbitPlane)(h:p∈Exterior):
    DifferentiableAt ℝ (sinhRatio S P) p ∧ DifferentiableAt ℝ (coshRatio S P) p ∧
    orbD 0 (sinhRatio S P) p=0 ∧ orbD 1 (coshRatio S P) p=0:=by
  have ld:DifferentiableAt ℝ P.lam p:=
    ((transport S P hD).lam3.differentiableOn (by decide) p h).differentiableAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h)
  obtain ⟨sd,cd,db⟩:=hyperbolic_boost_derivatives S P ld
  have ed:DifferentiableAt ℝ (fun p=>Real.exp (S.a p)) p:=
    (Real.contDiff_exp.comp S.a_smooth).differentiable (by simp) p
  have ud:DifferentiableAt ℝ S.U p:=(U_smooth S).differentiable (by simp) p
  have un: S.U p≠0:=(U_pos S h).ne'
  have b:=Q.carter_boost_transport S P hD ht hp hk he p h
  have bx:orbD 0 P.lam p/2*halfCosh S P p=
      (orbD 0 S.U p/S.U p-orbD 0 S.a p)*halfSinh S P p:=by
    have t:=b.1
    unfold boostRX logUX scaleX at t
    unfold halfCosh halfSinh
    apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero S.μ_pos.ne') (by norm_num:(2:ℝ)≠0))
    change S.μ⁻¹*2*(dxConformal P.lam p/2*((ep S P p+em S P p)/2))=
      S.μ⁻¹*2*((dxConformal S.U p/S.U p-dxConformal S.a p)*((ep S P p-em S P p)/2))
    linear_combination t
  have by':orbD 1 P.lam p/2*halfSinh S P p=
      (orbD 1 S.U p/S.U p-orbD 1 S.a p)*halfCosh S P p:=by
    have t:=b.2
    unfold boostRY logUY scaleY at t
    unfold halfSinh halfCosh
    change dyConformal P.lam p/2*((ep S P p-em S P p)/2)=
      (dyConformal S.U p/S.U p-dyConformal S.a p)*((ep S P p+em S P p)/2)
    linear_combination t/2
  have ui:DifferentiableAt ℝ (fun q=>(S.U q)⁻¹) p:=
    (hasDerivAt_inv un).differentiableAt.comp p ud
  refine ⟨?_,?_,?_,?_⟩
  · unfold sinhRatio
    simp only [div_eq_mul_inv]
    exact (ed.mul sd).mul ui
  · unfold coshRatio
    simp only [div_eq_mul_inv]
    exact (ed.mul cd).mul ui
  · unfold sinhRatio
    have nd:DifferentiableAt ℝ (fun q=>Real.exp (S.a q)*halfSinh S P q) p:=ed.mul sd
    rw [orbD_div_at nd ud un,orbD_mul_at ed sd,orbD_exp S.a_smooth,(db 0).1]
    apply div_eq_zero_iff.mpr
    left
    field_simp [un] at bx
    linear_combination Real.exp (S.a p)*bx/2
  · unfold coshRatio
    have nd:DifferentiableAt ℝ (fun q=>Real.exp (S.a q)*halfCosh S P q) p:=ed.mul cd
    rw [orbD_div_at nd ud un,orbD_mul_at ed cd,orbD_exp S.a_smooth,(db 1).2]
    apply div_eq_zero_iff.mpr
    left
    field_simp [un] at by'
    linear_combination Real.exp (S.a p)*by'/2

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
