module

public import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
public import TruthMines.Results.KerrDeSitterUniqueness.DotsRicciToRouthianBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Type-D transport on the actual reduced Einstein data

The chiral first-integrals follow from the exact Einstein and
Virasoro equations. This records only derivatives of the existing
geometric fields, as consequences of the vanishing frame defects. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
abbrev L := wirtingerAreaGrad S.μ S.U S.V
abbrev Sz := wirtingerRatioGrad S.μ S.U S.V
abbrev jz := wirtingerTwist S.μ S.V P.Y
abbrev β := coulombBoostDrift S.μ S.V P.Y P.lam
abbrev A := coulombShearA S.μ S.U S.V P.Y P.lam
abbrev C := coulombShearC S.μ S.U S.V P.Y P.lam
abbrev E := wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y
def F (p:OrbitPlane):ℂ:=A S P p+starRingEnd ℂ (L S p)
def G (p:OrbitPlane):ℂ:=C S P p+L S p
def H (p:OrbitPlane):ℂ:=(L S p*starRingEnd ℂ (L S p)-A S P p*C S P p)/2

theorem real_conj_dz (f:OrbitPlane→ℝ)(p:OrbitPlane):
    starRingEnd ℂ (dzConformal S.μ (fun q=>(f q:ℂ)) p)=
      dbarConformal S.μ (fun q=>(f q:ℂ)) p:=by
  rw [←dbarConformal_conj]
  congr 1
  funext q
  exact Complex.conj_ofReal _

theorem real_conj_dbar (f:OrbitPlane→ℝ)(p:OrbitPlane):
    starRingEnd ℂ (dbarConformal S.μ (fun q=>(f q:ℂ)) p)=
      dzConformal S.μ (fun q=>(f q:ℂ)) p:=by
  rw [←dzConformal_conj]
  congr 1
  funext q
  exact Complex.conj_ofReal _

/-- Derived interior transport identities. The fields, including the
Coulomb factor, are fixed by the original reduced spacetime data. -/
structure Transport : Prop where
  U3 : ContDiffOn ℝ 3 S.U Exterior
  V3 : ContDiffOn ℝ 3 S.V Exterior
  Y3 : ContDiffOn ℝ 3 P.Y Exterior
  lam3 : ContDiffOn ℝ 3 P.lam Exterior
  F2 : ComplexContDiffOn 2 (F S P) Exterior
  G2 : ComplexContDiffOn 2 (G S P) Exterior
  E2 : ComplexContDiffOn 2 (E S P) Exterior
  Az : ∀p∈Exterior,
    2*dzConformal S.μ (fun q=>(S.a q:ℂ)) p=G S P p+β S P p
  Ab : ∀p∈Exterior,
    2*dbarConformal S.μ (fun q=>(S.a q:ℂ)) p=F S P p-starRingEnd ℂ (β S P p)
  Fz : ∀p∈Exterior,dzConformal S.μ (F S P) p=H S P p
  Gb : ∀p∈Exterior,dbarConformal S.μ (G S P) p=H S P p
  Gz : ∀p∈Exterior,dzConformal S.μ (G S P) p=
    (β S P p+L S p/2)*G S P p-starRingEnd ℂ (C S P p)*F S P p/2
  Fb : ∀p∈Exterior,dbarConformal S.μ (F S P) p=
    (-starRingEnd ℂ (β S P p)+starRingEnd ℂ (L S p)/2)*F S P p-
      starRingEnd ℂ (A S P p)*G S P p/2
  Ez : ∀p∈Exterior,dzConformal S.μ (E S P) p= -(3/2:ℂ)*E S P p*G S P p
  Eb : ∀p∈Exterior,dbarConformal S.μ (E S P) p= -(3/2:ℂ)*E S P p*F S P p

theorem transport (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):Transport S P:=by
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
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
  have Sys:=einstein_implies_full_frame_defect_and_bochner_system hm O U3 V3 a3 Y3 l3' u0 v0
    hV hU hY hA hRS hRI hCoul
  rcases coulombFrameDefect_regularity_on_open S.μ S.Λ O U3 V3 a3 Y3 l3' u0 v0 with
    ⟨L2,_,_,_,_,A2,C2,E2,_,_,_,_,_,_⟩
  have F2:ComplexContDiffOn 2 (F S P) Exterior:=A2.add L2.conj
  have G2:ComplexContDiffOn 2 (G S P) Exterior:=C2.add L2
  have Az(p:OrbitPlane)(hp:p∈Exterior):2*dzConformal S.μ (fun q=>(S.a q:ℂ)) p=
       G S P p+β S P p:=by
    have z:2*dzConformal S.μ (fun q=>(S.a q:ℂ)) p-β S P p-L S p-C S P p=0:=(hD p hp).2.1
    unfold G
    linear_combination z
  have Ab(p:OrbitPlane)(hp:p∈Exterior):2*dbarConformal S.μ (fun q=>(S.a q:ℂ)) p=
       F S P p-starRingEnd ℂ (β S P p):=by
    have z:2*dbarConformal S.μ (fun q=>(S.a q:ℂ)) p+starRingEnd ℂ (β S P p)-
        starRingEnd ℂ (L S p)-A S P p=0:=(hD p hp).1
    unfold F
    linear_combination z
  have Nz(p:OrbitPlane)(hp:p∈Exterior):
      coulombWeylNp S.μ S.U S.V S.a P.Y P.lam p= -E S P p:=
    eq_neg_of_add_eq_zero_left ((hD p hp).2.2.1)
  have Nb(p:OrbitPlane)(hp:p∈Exterior):
      coulombWeylNm S.μ S.U S.V S.a P.Y P.lam p= -E S P p:=
    eq_neg_of_add_eq_zero_left ((hD p hp).2.2.2.1)
  have eqF(p:OrbitPlane)(hp:p∈Exterior):
      dzConformal S.μ (F S P) p=H S P p ∧
      dbarConformal S.μ (G S P) p=H S P p ∧
      dzConformal S.μ (G S P) p=
        (β S P p+L S p/2)*G S P p-starRingEnd ℂ (C S P p)*F S P p/2 ∧
      dbarConformal S.μ (F S P) p=
        (-starRingEnd ℂ (β S P p)+starRingEnd ℂ (L S p)/2)*F S P p-
          starRingEnd ℂ (A S P p)*G S P p/2:=by
    let q:=p
    have nh:=O.mem_nhds hp
    have U2p:ContDiffAt ℝ 2 S.U q:=(U3.contDiffAt nh).of_le (by norm_num)
    have V2p:ContDiffAt ℝ 2 S.V q:=(V3.contDiffAt nh).of_le (by norm_num)
    have a2p:ContDiffAt ℝ 2 S.a q:=(a3.contDiffAt nh).of_le (by norm_num)
    have Y2p:ContDiffAt ℝ 2 P.Y q:=(Y3.contDiffAt nh).of_le (by norm_num)
    have lam2p:ContDiffAt ℝ 2 P.lam q:=(l3'.contDiffAt nh).of_le (by norm_num)
    have CE:=sub_eq_zero.mp (hCoul q hp)
    obtain ⟨Lbz,_,_,_,Abp,Czp⟩:=conformal_wirtinger_b3_b4_of_einstein hm U2p V2p a2p Y2p lam2p
      (u0 q hp) (v0 q hp) (hV q hp) (hU q hp) (hY q hp) (hA q hp) CE
    have Lb:dbarConformal S.μ (L S) q=
        -(1/2:ℂ)*(S.Λ:ℂ)*(Real.exp (2*S.a q):ℂ)-L S q*starRingEnd ℂ (L S q):=by
      have h:=congrArg (starRingEnd ℂ) Lbz
      rw [←dbarConformal_conj] at h
      change dbarConformal S.μ (fun r=>starRingEnd ℂ (starRingEnd ℂ (L S r))) q= _ at h
      rw [mul_comm (L S q) (starRingEnd ℂ (L S q))]
      simpa only [Complex.conj_conj,map_sub,map_mul,map_neg,map_div₀,map_one,map_ofNat,
        Complex.conj_ofReal] using h
    have cross:=coulombShear_conj_cross_eq S.μ S.U S.V P.Y P.lam q
    have Lz:=virasoro_dz_areaGrad_identity (a:=S.a) (Y:=P.Y) hm U2p V2p (u0 q hp) (v0 q hp)
    rw [hRS q hp,hRI q hp] at Lz
    simp only [Complex.ofReal_zero,mul_zero,add_zero,zero_div,sub_zero] at Lz
    have Lzz:dzConformal S.μ (L S) q=2*dzConformal S.μ (fun r=>(S.a r:ℂ)) q*L S q-
        (1/2:ℂ)*((L S q)^2+A S P q*starRingEnd ℂ (C S P q)):=by
      rw [cross.1]
      linear_combination Lz
    have Lbb:dbarConformal S.μ (fun r=>starRingEnd ℂ (L S r)) q=
        2*dbarConformal S.μ (fun r=>(S.a r:ℂ)) q*starRingEnd ℂ (L S q)-
        (1/2:ℂ)*((starRingEnd ℂ (L S q))^2+starRingEnd ℂ (A S P q)*C S P q):=by
      rw [dbarConformal_conj,Lzz]
      simp only [map_sub,map_mul,map_pow,map_add,map_div₀,map_one,map_ofNat,Complex.conj_conj,real_conj_dz]
    have A_z:=coulombWeylNp_unfold_dzA S.μ S.U S.V S.a P.Y P.lam q
    have C_b:=coulombWeylNm_unfold_dbarC S.μ S.U S.V S.a P.Y P.lam q
    rw [Nz q hp] at A_z
    rw [Nb q hp] at C_b
    have az:=Az q hp
    have ab:=Ab q hp
    have Ad:ComplexDiffAt (A S P) q:=
      ⟨(A2.1.contDiffAt nh).differentiableAt (by decide),(A2.2.contDiffAt nh).differentiableAt (by decide)⟩
    have Cd:ComplexDiffAt (C S P) q:=
      ⟨(C2.1.contDiffAt nh).differentiableAt (by decide),(C2.2.contDiffAt nh).differentiableAt (by decide)⟩
    have Ld:ComplexDiffAt (L S) q:=
      ⟨(L2.1.contDiffAt nh).differentiableAt (by decide),(L2.2.contDiffAt nh).differentiableAt (by decide)⟩
    have B5:=coulombShear_mul_eq_b5 S.μ S.Λ S.U S.V S.a P.Y P.lam q
    unfold wirtingerCosmoWeightSq at B5
    rw [Complex.ofReal_add,←Complex.mul_conj,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat] at B5
    change A S P q*C S P q=L S q*starRingEnd ℂ (L S q)+
      (S.Λ:ℂ)/3*(Real.exp (2*S.a q):ℂ)-(Real.exp (2*S.a q):ℂ)*E S P q at B5
    refine ⟨?_,?_,?_,?_⟩
    · unfold F H
      rw [dzConformal_add S.μ Ad Ld.conj,A_z,Lbz]
      unfold G at az
      linear_combination (3/2:ℂ)*B5 + A S P q*az
    · unfold G H
      rw [dbarConformal_add S.μ Cd Ld,C_b,Lb]
      unfold F at ab
      linear_combination (3/2:ℂ)*B5 + C S P q*ab
    · unfold F G
      rw [dzConformal_add S.μ Cd Ld,Czp,Lzz]
      unfold G at az
      linear_combination L S q*az
    · unfold F G
      rw [dbarConformal_add S.μ Ad Ld.conj,Abp,Lbb]
      unfold F at ab
      linear_combination starRingEnd ℂ (L S q)*ab
  refine ⟨U3,V3,Y3,l3',F2,G2,E2,Az,Ab,fun p hp=>(eqF p hp).1,fun p hp=>(eqF p hp).2.1,
    fun p hp=>(eqF p hp).2.2.1,fun p hp=>(eqF p hp).2.2.2,?_,?_⟩
  · intro p hp
    have h:dzConformal S.μ (E S P) p=(3/2:ℂ)*
      (coulombWeylNp S.μ S.U S.V S.a P.Y P.lam p*C S P p-L S p*E S P p):=
      (Sys p hp).1.1
    rw [h,Nz p hp]
    unfold G
    ring
  · intro p hp
    have h:dbarConformal S.μ (E S P) p=(3/2:ℂ)*
      (coulombWeylNm S.μ S.U S.V S.a P.Y P.lam p*A S P p-starRingEnd ℂ (L S p)*E S P p):=
      (Sys p hp).1.2
    rw [h,Nb p hp]
    unfold F
    ring

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
