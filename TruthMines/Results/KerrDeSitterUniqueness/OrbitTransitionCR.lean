module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionMarks
import Mathlib.Tactic

/-! # Cauchy--Riemann equations with a globally fixed orientation
The genuine positive orbit metric determines the derivative as
a conformal matrix. Its determinant has a constant nonzero sign. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}{I:Between S T}(E:Extension I)

def aa (p:OrbitPlane):ℝ:=sx E*T.μ/S.μ*dxConformal (component I 2) p
def bb (p:OrbitPlane):ℝ:=sx E*T.μ*dyConformal (component I 2) p
def cc (p:OrbitPlane):ℝ:=sy E/S.μ*dxConformal (component I 3) p
def dd (p:OrbitPlane):ℝ:=sy E*dyConformal (component I 3) p

def positiveFactor (p:OrbitPlane):ℝ:=Real.exp (2*S.a p)/Real.exp (2*T.a (orbitMap I p))

theorem positiveFactor_pos(p:OrbitPlane):0<positiveFactor (I:=I) p:=
  div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem column_equations (p:OrbitPlane)(h:p∈Exterior):
    (aa E p)^2+(cc E p)^2=positiveFactor (I:=I) p ∧
    (bb E p)^2+(dd E p)^2=positiveFactor (I:=I) p ∧
    aa E p*bb E p+cc E p*dd E p=0:=by
  obtain ⟨_,_,_,_,_,_,_,x,y,z⟩:=metric_data I p h
  have s0:=S.μ_pos.ne'
  have A0:Real.exp (2*T.a (orbitMap I p))≠0:=(Real.exp_pos _).ne'
  constructor
  · unfold aa cc positiveFactor
    have e: (sx E*T.μ/S.μ*dxConformal (component I 2) p)^2+
        (sy E/S.μ*dxConformal (component I 3) p)^2=
        (T.μ^2*(dxConformal (component I 2) p)^2+(dxConformal (component I 3) p)^2)/S.μ^2:=by
      simp only [mul_pow,div_pow,sx_sq E,sy_sq E,one_mul]
      field_simp [s0]
    rw [e]
    field_simp [s0,A0]
    linear_combination x
  · constructor
    · unfold bb dd positiveFactor
      simp only [mul_pow,sx_sq E,sy_sq E,one_mul]
      apply (eq_div_iff A0).mpr
      linear_combination y
    · unfold aa bb cc dd
      have e:(sx E*T.μ/S.μ*dxConformal (component I 2) p)*
        (sx E*T.μ*dyConformal (component I 2) p)+
          (sy E/S.μ*dxConformal (component I 3) p)*(sy E*dyConformal (component I 3) p)=
        (T.μ^2*dxConformal (component I 2) p*dyConformal (component I 2) p+
          dxConformal (component I 3) p*dyConformal (component I 3) p)/S.μ:=by
        calc
          _=((sx E)^2*T.μ^2*dxConformal (component I 2) p*dyConformal (component I 2) p+
              (sy E)^2*dxConformal (component I 3) p*dyConformal (component I 3) p)/S.μ:=by ring
          _=_:=by rw [sx_sq E,sy_sq E,one_mul,one_mul]
      rw [e,z,zero_div]

def determinantSign(p:OrbitPlane):ℝ:=(aa E p*dd E p-bb E p*cc E p)/positiveFactor (I:=I) p

theorem sign_cases(p:OrbitPlane)(h:p∈Exterior):determinantSign E p=1∨determinantSign E p= -1:=by
  obtain ⟨h1,h2,h3⟩:=column_equations E p h
  let a:=aa E p
  let b:=bb E p
  let c:=cc E p
  let d:=dd E p
  let r:=positiveFactor (I:=I) p
  change a^2+c^2=r at h1
  change b^2+d^2=r at h2
  change a*b+c*d=0 at h3
  have e:(a*d-b*c)^2=r^2:=by
    calc
      _=(a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2:=by ring
      _=_:=by rw [h1,h2,h3];ring
  change (a*d-b*c)/r=1∨(a*d-b*c)/r= -1
  have r0:r≠0:=(positiveFactor_pos (I:=I) p).ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · left;rw [h,div_self r0]
  · right;rw [h,neg_div,div_self r0]

theorem CR_by_sign (p:OrbitPlane)(h:p∈Exterior):
    (determinantSign E p=1→aa E p=dd E p∧bb E p= -cc E p)∧
    (determinantSign E p= -1→aa E p= -dd E p∧bb E p=cc E p):=by
  obtain ⟨h1,h2,_⟩:=column_equations E p h
  let a:=aa E p
  let b:=bb E p
  let c:=cc E p
  let d:=dd E p
  let r:=positiveFactor (I:=I) p
  change a^2+c^2=r at h1
  change b^2+d^2=r at h2
  change (((a*d-b*c)/r=1)→a=d∧b= -c)∧(((a*d-b*c)/r= -1)→a= -d∧b=c)
  constructor
  · intro he
    have e:= (div_eq_iff (positiveFactor_pos (I:=I) p).ne').mp he
    have f:(a-d)^2+(b+c)^2=0:=by linear_combination h1+h2-2*e
    have a0:(a-d)^2=0:=by nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
    have b0:(b+c)^2=0:=by nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp a0),eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp b0)⟩
  · intro he
    have e:= (div_eq_iff (positiveFactor_pos (I:=I) p).ne').mp he
    have f:(a+d)^2+(b-c)^2=0:=by linear_combination h1+h2+2*e
    have a0:(a+d)^2=0:=by nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
    have b0:(b-c)^2=0:=by nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
    exact ⟨eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp a0),sub_eq_zero.mp (sq_eq_zero_iff.mp b0)⟩

private theorem partial_cont (i:Fin 4)(v:OrbitPlane):
    ContinuousOn (fun p=>fderiv ℝ (component I i) p v) Exterior:=by
  exact (((comp_smooth I i).fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo)
    (m:=1) (by simp)).clm_apply contDiffOn_const).continuousOn

theorem sign_cont:ContinuousOn (determinantSign E) Exterior:=by
  have cx(i:Fin 4):ContinuousOn (dxConformal (component I i)) Exterior:=partial_cont (I:=I) i (1,0)
  have cy(i:Fin 4):ContinuousOn (dyConformal (component I i)) Exterior:=partial_cont (I:=I) i (0,1)
  have hF:ContinuousOn (orbitMap I) Exterior:=
    ((comp_smooth I 2).continuousOn.prodMk (comp_smooth I 3).continuousOn)
  have hR:ContinuousOn (positiveFactor (I:=I)) Exterior:=by
    unfold positiveFactor
    exact (continuousOn_const.mul S.a_smooth.continuous.continuousOn).rexp.div
      ((continuousOn_const.mul (T.a_smooth.continuous.comp_continuousOn hF)).rexp)
      (fun p _=>(Real.exp_pos _).ne')
  unfold determinantSign aa bb cc dd
  exact (((continuousOn_const.mul (cx 2)).mul (continuousOn_const.mul (cy 3))).sub
    ((continuousOn_const.mul (cy 2)).mul (continuousOn_const.mul (cx 3)))).div hR
    (fun p _=>(positiveFactor_pos (I:=I) p).ne')

theorem constant_orientation:
    (∀ p∈Exterior,aa E p=dd E p∧bb E p= -cc E p)∨
    (∀ p∈Exterior,aa E p= -dd E p∧bb E p=cc E p):=by
  let o:OrbitPlane:=(Real.pi/2,Real.pi/2)
  have ho:o∈Exterior:=by
    have a:0<Real.pi/2:=by linarith [Real.pi_pos]
    have b:Real.pi/2<Real.pi:=by linarith [Real.pi_pos]
    exact ⟨⟨a,b⟩,⟨a,b⟩⟩
  have pre:IsPreconnected Exterior:=((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have eql:∀ p∈Exterior,determinantSign E p=determinantSign E o:=by
    intro p hp
    exact pre.constant_of_mapsTo (((Set.finite_singleton (-1:ℝ)).insert (1:ℝ)).isDiscrete)
      (sign_cont E) (fun x hx=>by simpa using sign_cases E x hx) hp ho
  rcases sign_cases E o ho with a|a
  · exact Or.inl (fun p hp=>(CR_by_sign E p hp).1 ((eql p hp).trans a))
  · exact Or.inr (fun p hp=>(CR_by_sign E p hp).2 ((eql p hp).trans a))

end TruthMines.Results.KerrDeSitterUniqueness.Transition
