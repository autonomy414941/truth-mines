module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonEndpointPhase
import Mathlib.Tactic

/-! # Synchronization of the two genuine horizon phases

The signed imaginary horizon moment fixes a nonzero common orientation.
Different cube-root phases force opposite projections of the horizon
edges onto their difference. The actual gradient relation instead
forces the same sign along the common axis direction, excluding the
different phases without imposing an area ceiling. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

private theorem nontrivial_cube_phase {η:ℂ}(hc:η^3=1)(hn:η≠1):
    η.re= -1/2∧Complex.normSq η=1:=by
  have e:η^2+η+1=0:=by
    have z:(η-1)*(η^2+η+1)=0:=by linear_combination hc
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hn)
  have er:=congrArg Complex.re e
  have ei:=congrArg Complex.im e
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,Complex.zero_re,Complex.zero_im] at er ei
  have hi:η.im≠0:=by
    intro z
    rw [z] at er
    nlinarith [sq_nonneg (η.re+1/2)]
  have re:η.re= -1/2:=by
    have z:(2*η.re+1)*η.im=0:=by linear_combination ei
    exact (show η.re= -1/2 by linarith [(mul_eq_zero.mp z).resolve_right hi])
  refine ⟨re,?_⟩
  rw [Complex.normSq_apply,re]
  rw [re] at er
  nlinarith

private theorem edge_phase_sync {η K u v:ℂ}{b c q Lb Lc e:ℝ}
    (ηc:η^3=1)(hp:0<b*c)(hb:0<Lb)(hc:0<Lc)
    (hu:u= -2*Complex.I*(b:ℂ))
    (hv:v= -2*Complex.I*η*(c:ℂ))
    (diff:v-u=(q:ℂ)*K)
    (pu:(u*starRingEnd ℂ K).re=Lb*e)
    (pv:(v*starRingEnd ℂ K).re=Lc*e):η=1:=by
  by_contra hn
  obtain ⟨re,ns⟩:=nontrivial_cube_phase ηc hn
  have E1:(u*starRingEnd ℂ (v-u)).re=4*(b*c*η.re-b^2):=by
    rw [hu,hv]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.neg_re,Complex.neg_im]
    ring
  have E2:(v*starRingEnd ℂ (v-u)).re=4*(c^2*Complex.normSq η-b*c*η.re):=by
    rw [hu,hv,Complex.normSq_apply]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.neg_re,Complex.neg_im]
    ring
  have un:(u*starRingEnd ℂ (v-u)).re<0:=by rw [E1,re];nlinarith [sq_nonneg b]
  have vp:0<(v*starRingEnd ℂ (v-u)).re:=by rw [E2,re,ns];nlinarith [sq_nonneg c]
  have U:(u*starRingEnd ℂ (v-u)).re=q*Lb*e:=by
    rw [diff]
    have ee:(u*starRingEnd ℂ ((q:ℂ)*K)).re=q*(u*starRingEnd ℂ K).re:=by
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.conj_re,Complex.conj_im]
      ring
    rw [ee,pu]
    ring
  have V:(v*starRingEnd ℂ (v-u)).re=q*Lc*e:=by
    rw [diff]
    have ee:(v*starRingEnd ℂ ((q:ℂ)*K)).re=q*(v*starRingEnd ℂ K).re:=by
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.conj_re,Complex.conj_im]
      ring
    rw [ee,pv]
    ring
  rw [U] at un
  rw [V] at vp
  have E:q*e<0:=by
    by_contra! z
    have h:=mul_nonneg hb.le z
    nlinarith
  have h:=mul_neg_of_pos_of_neg hc E
  nlinarith

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem rotating_phase_coefficients (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)(hJ:P.J≠0):
    ∃ζ:ℂ,ζ^3=1∧(ζ*Q.cT).im=0∧(ζ*Q.cP).im=0:=by
  obtain ⟨B⟩:=Q.endpoint_phase S P hD (x:=0) (Or.inl rfl)
  obtain ⟨C⟩:=Q.endpoint_phase S P hD (x:=Real.pi) (Or.inr rfl)
  let η:=B.ζ/C.ζ
  let K:=B.ζ*Q.cT
  let M:=B.ζ*Q.cP
  let Lb:=areaCoord S 0 Real.pi
  let Lc:=areaCoord S Real.pi Real.pi
  let a0:=axisLength S 0
  let aπ:=axisLength S Real.pi
  let u:=B.ζ*(Q.boundaryPhi S P (0,Real.pi)-Q.boundaryPhi S P (0,0))
  let v:=B.ζ*(Q.boundaryPhi S P (Real.pi,Real.pi)-Q.boundaryPhi S P (Real.pi,0))
  have z0:C.ζ≠0:=by
    intro z
    have e:=C.ζcube
    rw [z] at e
    norm_num at e
  have hc:η^3=1:=by unfold η;rw [div_pow,B.ζcube,C.ζcube,div_self (by norm_num: (1:ℂ)≠0)]
  have Lb0:0<Lb:=horizon_areaCoord_pos S 0
  have Lc0:0<Lc:=horizon_areaCoord_pos S Real.pi
  have tb0:0<B.t*C.t:=by
    rw [B.t_eq,C.t_eq]
    change 0<(4*P.J*B.k^2/Lb^2)*(4*P.J*C.k^2/Lc^2)
    rw [show (4*P.J*B.k^2/Lb^2)*(4*P.J*C.k^2/Lc^2)=
      (4*P.J)^2*(B.k^2*C.k^2)/(Lb^2*Lc^2) by ring]
    have h1:=B.kpos
    have h2:=C.kpos
    positivity
  have hu:u= -2*Complex.I*(B.t:ℂ):=by
    unfold u
    linear_combination B.south-B.north
  have hv:v= -2*Complex.I*η*(C.t:ℂ):=by
    have q:C.ζ*(Q.boundaryPhi S P (Real.pi,Real.pi)-Q.boundaryPhi S P (Real.pi,0))=
        -2*Complex.I*(C.t:ℂ):=by linear_combination C.south-C.north
    unfold v η
    field_simp [z0]
    linear_combination B.ζ*q
  have A(y:ℝ)(hy:y=0∨y=Real.pi):
      B.ζ*(Q.boundaryPhi S P (Real.pi,y)-Q.boundaryPhi S P (0,y))=
        (axisLength S y:ℂ)*K:=by
    rw [Q.axis_line S P hy]
    unfold K
    ring
  have diff:v-u=((aπ-a0:ℝ):ℂ)*K:=by
    have b:=A 0 (Or.inl rfl)
    have c:=A Real.pi (Or.inr rfl)
    change _=(a0:ℂ)*K at b
    change _=(aπ:ℂ)*K at c
    unfold v u
    push_cast
    linear_combination c-b
  have hp:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have ub:u= -Complex.I*(M+(S.drag (0,0):ℂ)*K)*(Lb:ℂ):=by
    have e:=Q.horizon_line S P (x:=0) (y:=Real.pi) (Or.inl rfl) hp
    unfold u M K Lb
    linear_combination B.ζ*e
  have vc:v= -Complex.I*(M+(S.drag (Real.pi,0):ℂ)*K)*(Lc:ℂ):=by
    have e:=Q.horizon_line S P (x:=Real.pi) (y:=Real.pi) (Or.inr rfl) hp
    unfold v M K Lc
    linear_combination B.ζ*e
  have pu:(u*starRingEnd ℂ K).re=Lb*(M*starRingEnd ℂ K).im:=by
    rw [ub]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
    ring
  have pv:(v*starRingEnd ℂ K).re=Lc*(M*starRingEnd ℂ K).im:=by
    rw [vc]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
    ring
  have same:η=1:=edge_phase_sync hc tb0 Lb0 Lc0 hu hv diff pu pv
  have ζeq:B.ζ=C.ζ:=(div_eq_one_iff_eq z0).mp same
  have n:=A 0 (Or.inl rfl)
  have s:=A Real.pi (Or.inr rfl)
  have n0:(a0:ℂ)*K=(C.s:ℂ)+Complex.I*(C.t:ℂ)-((B.s:ℂ)+Complex.I*(B.t:ℂ)):=by
    change _=(a0:ℂ)*K at n
    have cn:=C.north
    rw [←ζeq] at cn
    linear_combination -n+cn-B.north
  have s0:(aπ:ℂ)*K=(C.s:ℂ)-Complex.I*(C.t:ℂ)-((B.s:ℂ)-Complex.I*(B.t:ℂ)):=by
    change _=(aπ:ℂ)*K at s
    have cs:=C.south
    rw [←ζeq] at cs
    linear_combination -s+cs-B.south
  have ni:=congrArg Complex.im n0
  have si:=congrArg Complex.im s0
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,
    Complex.I_re,Complex.add_im,Complex.sub_im,zero_mul,mul_zero,one_mul,zero_add,add_zero] at ni si
  have a00:0<a0:=axisLength_positive S 0
  have aπ0:0<aπ:=axisLength_positive S Real.pi
  have Kre:K.im=0:=by
    have e:(a0+aπ)*K.im=0:=by linear_combination ni+si
    exact (mul_eq_zero.mp e).resolve_left (add_pos a00 aπ0).ne'
  have ui:=congrArg Complex.re hu
  rw [ub] at ui
  norm_num [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,Kre] at ui
  have Mre:M.im=0:=ui.resolve_right Lb0.ne'
  exact ⟨B.ζ,B.ζcube,Kre,Mre⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
