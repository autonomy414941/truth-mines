module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedAreaDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Exact product law for the true cyclic-orbit determinant -/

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

theorem separated_area_product (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    ∃k:ℝ,k≠0∧∀p∈closedOrbitRect2,S.U p*S.V p=k*Q.Rx S P p.1*Q.Py S P p.2:=by
  let r:=fun p:OrbitPlane=>Q.Rx S P p.1
  let s:=fun p:OrbitPlane=>Q.Py S P p.2
  let ρ:=fun p:OrbitPlane=>S.U p*S.V p
  let d:=fun p:OrbitPlane=>r p*s p
  let R:=fun p:OrbitPlane=>ρ p/d p
  have rs:ContDiff ℝ ∞ r:=(Q.Rx_smooth S P).comp contDiff_fst
  have ss:ContDiff ℝ ∞ s:=(Q.Py_smooth S P).comp contDiff_snd
  have ρs:ContDiff ℝ ∞ ρ:=(U_smooth S).mul (V_smooth S)
  have ds:ContDiff ℝ ∞ d:=rs.mul ss
  have den(p:OrbitPlane)(hq:p∈Exterior):d p≠0:=
    mul_ne_zero (Q.Rx_ne S P hT hq.1) (Q.Py_ne S P hD hJ ht hp hq.2)
  have D(p:OrbitPlane)(hq:p∈Exterior):DifferentiableAt ℝ R p:=by
    unfold R
    simp only [div_eq_mul_inv]
    exact (ρs.differentiable (by simp) p).mul ((hasDerivAt_inv (den p hq)).differentiableAt.comp p
      (ds.differentiable (by simp) p))
  have dr(p:OrbitPlane)(hq:p∈Exterior):
      orbD 0 r p=r p*(orbD 0 S.U p/S.U p+orbD 0 S.V p/S.V p)∧orbD 1 r p=0:=by
    obtain ⟨rx,ry⟩:=derivatives_first ((Q.Rx_smooth S P).differentiable (by simp) p.1)
    obtain ⟨Rxx,Pyy⟩:=Q.separated_density_derivatives S P hD ht hp p hq
    change S.μ⁻¹*deriv (Q.Rx S P) p.1=r p*S.μ⁻¹*(orbD 0 S.U p/S.U p+orbD 0 S.V p/S.V p) at Rxx
    change orbD 0 r p=deriv (Q.Rx S P) p.1 at rx
    change orbD 1 r p=0 at ry
    refine ⟨?_,ry⟩
    rw [rx]
    apply mul_left_cancel₀ (inv_ne_zero S.μ_pos.ne')
    linear_combination Rxx
  have dp(p:OrbitPlane)(hq:p∈Exterior):
      orbD 0 s p=0∧orbD 1 s p=s p*(orbD 1 S.U p/S.U p+orbD 1 S.V p/S.V p):=by
    obtain ⟨px,py⟩:=derivatives_second ((Q.Py_smooth S P).differentiable (by simp) p.2)
    obtain ⟨Rxx,Pyy⟩:=Q.separated_density_derivatives S P hD ht hp p hq
    change orbD 0 s p=0 at px
    change orbD 1 s p=deriv (Q.Py S P) p.2 at py
    refine ⟨px,?_⟩
    rw [py]
    exact Pyy
  have zero(p:OrbitPlane)(hq:p∈Exterior):orbD 0 R p=0∧orbD 1 R p=0:=by
    unfold R
    constructor
    · rw [orbD_div_at (ρs.differentiable (by simp) p) (ds.differentiable (by simp) p) (den p hq)]
      have e:orbD 0 ρ p=orbD 0 S.U p*S.V p+S.U p*orbD 0 S.V p:=
        orbD_mul (U_smooth S) (V_smooth S) p 0
      have ee:orbD 0 d p=orbD 0 r p*s p+r p*orbD 0 s p:=orbD_mul rs ss p 0
      rw [e,ee,(dr p hq).1,(dp p hq).1]
      unfold ρ d
      field_simp [(U_pos S hq).ne',(V_pos S hq).ne']
      ring
    · rw [orbD_div_at (ρs.differentiable (by simp) p) (ds.differentiable (by simp) p) (den p hq)]
      have e:orbD 1 ρ p=orbD 1 S.U p*S.V p+S.U p*orbD 1 S.V p:=
        orbD_mul (U_smooth S) (V_smooth S) p 1
      have ee:orbD 1 d p=orbD 1 r p*s p+r p*orbD 1 s p:=orbD_mul rs ss p 1
      rw [e,ee,(dr p hq).2,(dp p hq).2]
      unfold ρ d
      field_simp [(U_pos S hq).ne',(V_pos S hq).ne']
      ring
  have z(p:OrbitPlane)(hq:p∈Exterior):dzConformal S.μ (fun q=>(R q:ℂ)) p=0:=by
    rw [dzConformal_ofReal]
    change _=_
    have h0:dxConformal R p=0:=(zero p hq).1
    have h1:dyConformal R p=0:=(zero p hq).2
    rw [h0,h1]
    simp
  have b(p:OrbitPlane)(hq:p∈Exterior):dbarConformal S.μ (fun q=>(R q:ℂ)) p=0:=by
    rw [dbarConformal_ofReal]
    have h0:dxConformal R p=0:=(zero p hq).1
    have h1:dyConformal R p=0:=(zero p hq).2
    rw [h0,h1]
    simp
  have const:=chiral_const_on
    ((convex_Ioo (0:ℝ) Real.pi).prod (convex_Ioo (0:ℝ) Real.pi)) (isOpen_Ioo.prod isOpen_Ioo)
    S.μ_pos.ne' (fun p hp=>ComplexDiffAt.ofReal (D p hp)) z b
  let p0:OrbitPlane:=(Real.pi/2,Real.pi/2)
  have h0:p0∈Exterior:=⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
  let k:=R p0
  have k0:k≠0:=div_ne_zero (mul_ne_zero (U_pos S h0).ne' (V_pos S h0).ne') (den p0 h0)
  refine ⟨k,k0,?_⟩
  have e:EqOn ρ (fun p=>k*r p*s p) Exterior:=by
    intro p hq
    have c:=congrArg Complex.re (const p hq p0 h0)
    change R p=k at c
    change ρ p/d p=k at c
    have e:ρ p=k*d p:=(div_eq_iff (den p hq)).mp c
    change _=_
    rw [e]
    unfold d
    ring
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact e.of_subset_closure ρs.continuous.continuousOn
    ((continuous_const.mul rs.continuous).mul ss.continuous).continuousOn
    (show Exterior⊆closedOrbitRect2 from cl ▸ subset_closure) (cl ▸ subset_rfl)

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
