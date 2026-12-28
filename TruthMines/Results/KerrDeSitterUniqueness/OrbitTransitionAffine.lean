module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionCR
public import TruthMines.Results.KerrDeSitterUniqueness.MarkedRectangleRigidity
public import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic

/-! # Affine rigidity of the orbit map of any equivariant isometry
The marked, normalized map is holomorphic or antiholomorphic.
Cauchy--Goursat excludes the latter and fixes the rectangle width;
the maximum modulus argument then gives the exact affine map. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.MarkedRectangle
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}{I:Between S T}(E:Extension I)

def src (S:Space):ℂ→L[ℝ]OrbitPlane :=
  (S.μ⁻¹ • Complex.reCLM).prod Complex.imCLM

theorem src_apply(S:Space)(z:ℂ):src S z=(z.re/S.μ,z.im):=by
  ext <;> simp [src,div_eq_mul_inv,mul_comm]

theorem src_box(z:ℂ)(h:z∈box (S.μ*Real.pi) Real.pi):src S z∈closedOrbitRect2:=by
  rw [src_apply]
  exact ⟨⟨div_nonneg h.1.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using h.1.2)⟩,h.2⟩

theorem src_inside(z:ℂ)(h:z∈inside (S.μ*Real.pi) Real.pi):src S z∈Exterior:=by
  rw [src_apply]
  exact ⟨⟨div_pos h.1.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using h.1.2)⟩,h.2⟩

def normalized (ε:ℝ)(z:ℂ):ℂ:=Complex.equivRealProdCLM.symm
  (sx E*T.μ*((E.F (src S z)).1-x0 E),ε*sy E*((E.F (src S z)).2-y0 E))

theorem normalized_cont(ε:ℝ):Continuous (normalized E ε):=by
  unfold normalized
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul ((E.cont.comp (src S).continuous).fst.sub continuous_const)).prodMk
      (continuous_const.mul ((E.cont.comp (src S).continuous).snd.sub continuous_const)))

theorem normalized_boundary(ε:ℝ):
    (∀ x∈Icc 0 (S.μ*Real.pi),(normalized E ε (x:ℂ)).im=0)∧
    (∀ x∈Icc 0 (S.μ*Real.pi),(normalized E ε ((x:ℂ)+Real.pi*Complex.I)).im=ε*Real.pi)∧
    (∀ y∈Icc 0 Real.pi,(normalized E ε ((y:ℂ)*Complex.I)).re=0)∧
    (∀ y∈Icc 0 Real.pi,(normalized E ε ((S.μ*Real.pi:ℝ)+y*Complex.I)).re=T.μ*Real.pi):=by
  have d(x:ℝ)(hx:x∈Icc 0 (S.μ*Real.pi)):x/S.μ∈Icc 0 Real.pi:=
    ⟨div_nonneg hx.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx.2)⟩
  constructor
  · intro x hx
    change ε*sy E*((E.F (src S (x:ℂ))).2-y0 E)=0
    rw [src_apply]
    simp only [Complex.ofReal_re,Complex.ofReal_im]
    rw [bottom_mark E _ (d x hx),sub_self,mul_zero]
  · constructor
    · intro x hx
      change ε*sy E*((E.F (src S ((x:ℂ)+Real.pi*Complex.I))).2-y0 E)=_
      rw [src_apply]
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero]
      rw [top_mark E _ (d x hx)]
      calc
        _=ε*(sy E*(Real.pi-2*y0 E)):=by ring
        _=_:=by rw [sy_height E]
    · constructor
      · intro y hy
        change sx E*T.μ*((E.F (src S ((y:ℂ)*Complex.I))).1-x0 E)=0
        rw [src_apply]
        simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          I_re,I_im,mul_zero,mul_one,zero_mul,zero_add,sub_zero,zero_div]
        rw [add_zero,left_mark E _ hy,sub_self,mul_zero]
      · intro y hy
        change sx E*T.μ*((E.F (src S ((S.μ*Real.pi:ℝ)+y*Complex.I))).1-x0 E)=_
        rw [src_apply]
        simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero]
        have ee:S.μ*Real.pi/S.μ=Real.pi:=by field_simp [S.μ_pos.ne']
        rw [ee,right_mark E _ hy]
        calc
          _=T.μ*(sx E*(Real.pi-2*x0 E)):=by ring
          _=_:=by rw [sx_width E]

private theorem derivative_src (i:Fin 4)(z:ℂ)(h:z∈inside (S.μ*Real.pi) Real.pi):
    let f:=component I i
    let p:=src S z
    HasFDerivAt (f∘src S) ((fderiv ℝ f p).comp (src S)) z:=by
  intro f p
  have d:DifferentiableAt ℝ f p:=
    ((comp_smooth I i).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (src_inside z h))).differentiableAt (by simp)
  exact d.hasFDerivAt.comp z (src S).hasFDerivAt

theorem normalized_derivative(ε:ℝ)(z:ℂ)(h:z∈inside (S.μ*Real.pi) Real.pi):
    DifferentiableAt ℝ (normalized E ε) z ∧
    fderiv ℝ (normalized E ε) z 1=Complex.equivRealProdCLM.symm (aa E (src S z),ε*cc E (src S z)) ∧
    fderiv ℝ (normalized E ε) z Complex.I=Complex.equivRealProdCLM.symm (bb E (src S z),ε*dd E (src S z)):=by
  let p:=src S z
  let L2:ℂ→L[ℝ]ℝ:=(sx E*T.μ) • ((fderiv ℝ (component I 2) p).comp (src S))
  let L3:ℂ→L[ℝ]ℝ:=(ε*sy E) • ((fderiv ℝ (component I 3) p).comp (src S))
  let L:ℂ→L[ℝ]ℂ:=Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (L2.prod L3)
  have h2:HasFDerivAt (fun w=>sx E*T.μ*(component I 2 (src S w)-x0 E)) L2 z:=
    ((derivative_src 2 z h).sub_const _).const_mul _
  have h3:HasFDerivAt (fun w=>ε*sy E*(component I 3 (src S w)-y0 E)) L3 z:=
    ((derivative_src 3 z h).sub_const _).const_mul _
  have ev: normalized E ε =ᶠ[𝓝 z]
      fun w=>Complex.equivRealProdCLM.symm
        (sx E*T.μ*(component I 2 (src S w)-x0 E),ε*sy E*(component I 3 (src S w)-y0 E)):=by
    filter_upwards [(isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds h] with w hw
    unfold normalized
    rw [E.eq (src_inside w hw)]
    rfl
  have d:HasFDerivAt (normalized E ε) L z:=
    (Complex.equivRealProdCLM.symm.hasFDerivAt.comp z (h2.prodMk h3)).congr_of_eventuallyEq ev
  have src1:src S 1=S.μ⁻¹ • (1,0):=by ext <;> simp [src]
  have srcI:src S Complex.I=(0,1):=by rw [src_apply];simp
  refine ⟨d.differentiableAt,?_,?_⟩
  · rw [d.fderiv]
    change Complex.equivRealProdCLM.symm ((sx E*T.μ)*fderiv ℝ (component I 2) p (src S 1),
      (ε*sy E)*fderiv ℝ (component I 3) p (src S 1))=_
    rw [src1,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    congr 1
    ext <;> change _ = _
    · unfold aa dxConformal directional
      change _=sx E*T.μ/S.μ*fderiv ℝ (component I 2) p (1,0)
      ring
    · unfold cc dxConformal directional
      change _=ε*(sy E/S.μ*fderiv ℝ (component I 3) p (1,0))
      ring
  · rw [d.fderiv]
    change Complex.equivRealProdCLM.symm ((sx E*T.μ)*fderiv ℝ (component I 2) p (src S Complex.I),
      (ε*sy E)*fderiv ℝ (component I 3) p (src S Complex.I))=_
    rw [srcI]
    congr 1
    ext
    · rfl
    · unfold dd dyConformal directional
      change _=ε*(sy E*fderiv ℝ (component I 3) p (0,1))
      ring

theorem normalized_holomorphic(ε:ℝ)(he:ε^2=1)
    (hCR:∀ p∈Exterior,aa E p=ε*dd E p∧bb E p= -(ε*cc E p)):
    DifferentiableOn ℂ (normalized E ε) (inside (S.μ*Real.pi) Real.pi):=by
  intro z hz
  obtain ⟨d,h1,hI⟩:=normalized_derivative E ε z hz
  have e:=hCR (src S z) (src_inside z hz)
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨d,?_⟩
  rw [h1,hI]
  apply Complex.ext
  · rw [smul_eq_mul,Complex.mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact e.2
  · rw [smul_eq_mul,Complex.mul_im,I_re,I_im,zero_mul,one_mul,zero_add]
    exact e.1.symm

theorem affine_orbit:
    S.μ=T.μ ∧ ∀ p∈closedOrbitRect2,
      E.F p=(x0 E+sx E*p.1,y0 E+sy E*p.2):=by
  let L:=S.μ*Real.pi
  let K:=T.μ*Real.pi
  have lp:0<L:=mul_pos S.μ_pos Real.pi_pos
  have kp:0<K:=mul_pos T.μ_pos Real.pi_pos
  have ho:∀ε:ℝ,(∀ p∈Exterior,aa E p=ε*dd E p∧bb E p= -(ε*cc E p))→ε^2=1→K*Real.pi=L*(ε*Real.pi):=by
    intro ε h he
    obtain ⟨b,t,l,r⟩:=normalized_boundary E ε
    exact width_relation L K Real.pi (ε*Real.pi) lp Real.pi_pos (normalized E ε)
      (normalized_cont E ε).continuousOn (normalized_holomorphic E ε he h) b t l r
  have hCR:∀ p∈Exterior,aa E p=dd E p∧bb E p= -cc E p:=by
    rcases constant_orientation E with h|h
    · exact h
    · have e:=ho (-1) (fun p hp=>by simpa using h p hp) (by norm_num)
      exfalso
      have a:0<K*Real.pi:=mul_pos kp Real.pi_pos
      have b:L*((-1:ℝ)*Real.pi)<0:=mul_neg_of_pos_of_neg lp (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
      linarith
  have hCR1:∀ p∈Exterior,aa E p=1*dd E p∧bb E p= -(1*cc E p):=by
    simpa using hCR
  have eq:=ho 1 hCR1 (by norm_num)
  have e:K=L:=mul_right_cancel₀ Real.pi_pos.ne' (by simpa using eq)
  have μ:S.μ=T.μ:=mul_right_cancel₀ Real.pi_pos.ne' e.symm
  let G:ℂ→ℂ:=fun z=>normalized E 1 z-z
  have hc:ContinuousOn G (box L Real.pi):=((normalized_cont E 1).sub continuous_id).continuousOn
  have hd:DifferentiableOn ℂ G (inside L Real.pi):=
    (normalized_holomorphic E 1 (by norm_num) hCR1).sub differentiableOn_id
  obtain ⟨b,t,l,r⟩:=normalized_boundary E 1
  have hor:∀ z∈box L Real.pi,z.im=0∨z.im=Real.pi→(G z).im=0:=by
    intro z hz hi
    have hZ:z=(z.re:ℂ)+z.im*Complex.I:=(Complex.re_add_im z).symm
    rcases hi with h|h
    · have zz:z=(z.re:ℂ):=by rw [hZ,h];simp
      have ev:=b z.re hz.1
      change (normalized E 1 z).im-z.im=0
      rw [zz] at *
      simpa using ev
    · have zz:z=(z.re:ℂ)+Real.pi*Complex.I:=by
        calc z=_:=hZ
             _=_:=by rw [h]
      have ev:=t z.re hz.1
      change (normalized E 1 z).im-z.im=0
      rw [←zz] at ev
      rw [ev,h,one_mul,sub_self]
  have vert:∀ z∈box L Real.pi,z.re=0∨z.re=L→(G z).re=0:=by
    intro z hz hi
    have hZ:z=(z.re:ℂ)+z.im*Complex.I:=(Complex.re_add_im z).symm
    rcases hi with h|h
    · have zz:z=(z.im:ℂ)*Complex.I:=by rw [hZ,h];simp
      have ev:=l z.im hz.2
      change (normalized E 1 z).re-z.re=0
      rw [←zz] at ev
      rw [ev,h,sub_self]
    · have zz:z=(L:ℂ)+z.im*Complex.I:=by
        calc z=_:=hZ
             _=_:=by rw [h]
      have ev:=r z.im hz.2
      change (normalized E 1 z).re-z.re=0
      change (normalized E 1 ((L:ℝ)+z.im*Complex.I)).re=K at ev
      rw [e,←zz] at ev
      rw [ev,h,sub_self]
  have zero:=displacement_zero L Real.pi lp Real.pi_pos G hc hd hor vert
  refine ⟨μ,?_⟩
  intro p hp
  let z:ℂ:=Complex.equivRealProdCLM.symm (S.μ*p.1,p.2)
  have hz:z∈box L Real.pi:=by
    exact ⟨⟨mul_nonneg S.μ_pos.le hp.1.1,mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩,hp.2⟩
  have e0:normalized E 1 z=z:=sub_eq_zero.mp (zero hz)
  have sp:src S z=p:=by
    rw [src_apply]
    ext
    · change (S.μ*p.1)/S.μ=p.1
      field_simp [S.μ_pos.ne']
    · rfl
  have X:=congrArg Complex.re e0
  have Y:=congrArg Complex.im e0
  change sx E*T.μ*((E.F (src S z)).1-x0 E)=S.μ*p.1 at X
  change 1*sy E*((E.F (src S z)).2-y0 E)=p.2 at Y
  rw [sp,←μ] at X
  rw [sp,one_mul] at Y
  have xx:sx E*((E.F p).1-x0 E)=p.1:=by
    apply mul_left_cancel₀ S.μ_pos.ne'
    linear_combination X
  have yy:sy E*((E.F p).2-y0 E)=p.2:=Y
  apply Prod.ext
  · change (E.F p).1=x0 E+sx E*p.1
    linear_combination sx E*xx-((E.F p).1-x0 E)*(sx_sq E)
  · change (E.F p).2=y0 E+sy E*p.2
    linear_combination sy E*yy-((E.F p).2-y0 E)*(sy_sq E)

end TruthMines.Results.KerrDeSitterUniqueness.Transition
