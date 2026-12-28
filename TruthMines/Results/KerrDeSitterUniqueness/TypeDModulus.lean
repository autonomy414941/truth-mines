module

public import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
public import TruthMines.Results.KerrDeSitterUniqueness.DotsRicciToRouthianBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Exact type-D Weyl modulus

The vanishing frame defects and the true Bianchi equations eliminate
the variable Coulomb drift from the derivative of E times its
conjugate. On the connected rectangle this gives the global positive
constant for the conformally normalized Weyl modulus. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem real_dz_trivial (μ:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    starRingEnd ℂ (dbarConformal μ (fun z=>(f z:ℂ)) p)=
      dzConformal μ (fun z=>(f z:ℂ)) p:=by
  rw [←dzConformal_conj]
  congr 1
  funext q
  exact Complex.conj_ofReal _

theorem typeD_weyl_modulus (S:Space)(P:ReducedConformalRouthianPackage S)
    (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    ∃c:ℝ,0<c∧∀p∈Exterior,
      Real.exp (6*S.a p)*
        Complex.normSq (wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y p)=c:=by
  let E:=wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y
  let β:=coulombBoostDrift S.μ S.V P.Y P.lam
  let L:=wirtingerAreaGrad S.μ S.U S.V
  let A:=coulombShearA S.μ S.U S.V P.Y P.lam
  let C:=coulombShearC S.μ S.U S.V P.Y P.lam
  let ff:=fun q=>Real.exp (6*S.a q)
  let g:=fun q=>ff q*Complex.normSq (E q)
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have CV:Convex ℝ Exterior:=(convex_Ioo _ _).prod (convex_Ioo _ _)
  have U3:ContDiffOn ℝ 3 S.U Exterior:=((U_smooth S).of_le (by simp)).contDiffOn
  have V3:ContDiffOn ℝ 3 S.V Exterior:=((V_smooth S).of_le (by simp)).contDiffOn
  have a3:ContDiffOn ℝ 3 S.a Exterior:=(S.a_smooth.of_le (by simp)).contDiffOn
  rcases P.smooth_conformal with ⟨hm,hΛ,Ω,u,v,l,jx,jy,OΩ,sub,u3,v3,aa3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,hRS,hRI,hCoul,strut⟩
  have l3':ContDiffOn ℝ 3 P.lam Exterior:=by
    have h:ContDiffOn ℝ 3 (fun q:OrbitPlane=>Real.sin q.1*Real.sin q.2*l q) Ω:=
      (((Real.contDiff_sin.comp contDiff_fst).contDiffOn.mul
        (Real.contDiff_sin.comp contDiff_snd).contDiffOn).mul l3)
    exact (h.congr lf).mono (fun q hq=>sub ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
  have u0:∀q∈Exterior,S.U q≠0:=fun q hq=>(U_pos S hq).ne'
  have v0:∀q∈Exterior,S.V q≠0:=fun q hq=>(V_pos S hq).ne'
  have B:=einstein_implies_full_frame_defect_and_bochner_system hm O U3 V3 a3 Y3 l3' u0 v0
    hV hU hY hA hRS hRI hCoul
  rcases coulombFrameDefect_regularity_on_open S.μ S.Λ O U3 V3 a3 Y3 l3' u0 v0 with
    ⟨_,_,_,_,_,_,_,E2,_,_,_,_,_,_⟩
  have Ereg:ComplexContDiffOn 2 E Exterior:=E2
  have ffreg:ContDiff ℝ ∞ ff:=Real.contDiff_exp.comp (contDiff_const.mul S.a_smooth)
  have g1:ContDiffOn ℝ 1 g Exterior:=by
    unfold g
    simp only [Complex.normSq_apply]
    exact (ffreg.of_le (by simp)).contDiffOn.mul
      (((Ereg.1.of_le (by norm_num)).mul (Ereg.1.of_le (by norm_num))).add
        ((Ereg.2.of_le (by norm_num)).mul (Ereg.2.of_le (by norm_num))))
  have dzg(p:OrbitPlane)(hp:p∈Exterior):
      dzConformal S.μ (fun q=>(g q:ℂ)) p=0:=by
    have da:DifferentiableAt ℝ S.a p:=(S.a_smooth.differentiable (by simp) p)
    have Ed:ComplexDiffAt E p:=
      ⟨(Ereg.1.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide),
       (Ereg.2.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide)⟩
    have Bp:=
      B p hp
    obtain ⟨Bt1,Bt2,Mp,Mm,neE,_,_⟩:=hD p hp
    change _=0 at Bt1
    change _=0 at Bt2
    have Np:coulombWeylNp S.μ S.U S.V S.a P.Y P.lam p= -E p:=by
      change coulombWeylNp S.μ S.U S.V S.a P.Y P.lam p+E p=0 at Mp
      exact eq_neg_of_add_eq_zero_left Mp
    have Nm:coulombWeylNm S.μ S.U S.V S.a P.Y P.lam p= -E p:=by
      change coulombWeylNm S.μ S.U S.V S.a P.Y P.lam p+E p=0 at Mm
      exact eq_neg_of_add_eq_zero_left Mm
    have CA:C p+L p=2*dzConformal S.μ (fun q=>(S.a q:ℂ)) p-β p:=by
      change 2*dzConformal S.μ (fun q=>(S.a q:ℂ)) p-β p-L p-C p=0 at Bt2
      linear_combination -Bt2
    have AA:A p+starRingEnd ℂ (L p)=2*dbarConformal S.μ (fun q=>(S.a q:ℂ)) p+starRingEnd ℂ (β p):=by
      change 2*dbarConformal S.μ (fun q=>(S.a q:ℂ)) p+
        starRingEnd ℂ (β p)-starRingEnd ℂ (L p)-A p=0 at Bt1
      linear_combination -Bt1
    have Ez:dzConformal S.μ E p=(E p)*
      (-3*dzConformal S.μ (fun q=>(S.a q:ℂ)) p+(3/2:ℂ)*β p):=by
      have h:=Bp.1.1
      change dzConformal S.μ E p=(3/2:ℂ)*
        (coulombWeylNp S.μ S.U S.V S.a P.Y P.lam p*C p-L p*E p) at h
      rw [h,Np,show (-E p*C p-L p*E p) = -E p*(C p+L p) by ring,CA]
      ring
    have Eb:dbarConformal S.μ E p=E p*
      (-3*dbarConformal S.μ (fun q=>(S.a q:ℂ)) p-(3/2:ℂ)*starRingEnd ℂ (β p)):=by
      have h:=Bp.1.2
      change dbarConformal S.μ E p=(3/2:ℂ)*
        (coulombWeylNm S.μ S.U S.V S.a P.Y P.lam p*A p-starRingEnd ℂ (L p)*E p) at h
      rw [h,Nm,show (-E p*A p-starRingEnd ℂ (L p)*E p) = -E p*(A p+starRingEnd ℂ (L p)) by ring,AA]
      ring
    have Ec:dzConformal S.μ (fun q=>starRingEnd ℂ (E q)) p=
      starRingEnd ℂ (E p)*(-3*dzConformal S.μ (fun q=>(S.a q:ℂ)) p-(3/2:ℂ)*β p):=by
      rw [dzConformal_conj,Eb]
      simp only [map_mul,map_sub,map_neg,map_div₀,map_ofNat,Complex.conj_conj,real_dz_trivial]
    have EF:dzConformal S.μ (fun q=>(ff q:ℂ)) p=
        (ff p:ℂ)*(6*dzConformal S.μ (fun q=>(S.a q:ℂ)) p):=by
      unfold ff
      have hd:DifferentiableAt ℝ (fun q:OrbitPlane=>6*S.a q) p:=
        (differentiableAt_const (6:ℝ)).fun_mul da
      rw [dzConformal_exp_ofReal S.μ hd]
      rw [show (fun q=>((6*S.a q:ℝ):ℂ))=(fun q=>(6:ℂ)*(S.a q:ℂ)) by
        funext q;push_cast;norm_num]
      rw [dzConformal_const_mul S.μ 6 (ComplexDiffAt.ofReal da)]
    have hprod:(fun q=>(g q:ℂ))=
        fun q=>(ff q:ℂ)*(E q*starRingEnd ℂ (E q)):=by
      funext q
      unfold g
      rw [Complex.ofReal_mul,Complex.mul_conj]
    rw [hprod,dzConformal_mul S.μ (ComplexDiffAt.ofReal (ffreg.differentiable (by simp) p)) (Ed.mul Ed.conj),
      dzConformal_mul S.μ Ed Ed.conj,EF,Ez,Ec]
    ring
  have GD:∀p∈Exterior,fderiv ℝ g p=0:=by
    intro p hp
    have Z:=dzg p hp
    rw [dzConformal_ofReal] at Z
    have xr:=congrArg Complex.re Z
    have yi:=congrArg Complex.im Z
    simp [Complex.mul_re,Complex.sub_re,Complex.I_re,Complex.I_im,←Complex.ofReal_inv] at xr
    simp [Complex.mul_im,Complex.sub_im,Complex.I_re,Complex.I_im,←Complex.ofReal_inv] at yi
    have dx:dxConformal g p=0:=xr.resolve_left hm
    have dy:dyConformal g p=0:=yi
    apply ContinuousLinearMap.ext
    intro u
    have split:u=u.1 • planarBasis 0+u.2 • planarBasis 1:=by ext <;> simp [planarBasis]
    nth_rw 1 [split]
    rw [map_add,map_smul,map_smul]
    change u.1*dxConformal g p+u.2*dyConformal g p=0
    rw [dx,dy]
    ring
  let p₀:OrbitPlane:=(Real.pi/2,Real.pi/2)
  have p₀in:p₀∈Exterior:=⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
  have nz:E p₀≠0:=(hD p₀ p₀in).2.2.2.2.1
  refine ⟨g p₀,mul_pos (Real.exp_pos _) (Complex.normSq_pos.mpr nz),?_⟩
  intro p hp
  exact CV.is_const_of_fderivWithin_eq_zero (g1.differentiableOn (by decide))
    (fun q hq=>by rw [fderivWithin_of_isOpen O hq,GD q hq]) hp p₀in

end TruthMines.Results.KerrDeSitterUniqueness
