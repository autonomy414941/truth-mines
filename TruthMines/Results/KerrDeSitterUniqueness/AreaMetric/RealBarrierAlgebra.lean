module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SlowRotationGapConstants
import Mathlib.Tactic

/-! # Real orthonormal-frame completion of the negative Weyl barrier.
The real variables are the *full* physical gradients of log density,
log ratio, and the normalized twist, rather than their half-sized
complex components. The Hessian of the log density is fixed by the
native horizontal Einstein equation. Completing the two remaining
Hessian squares gives the contact bound without a Coulomb gauge. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

abbrev RVec:=ℝ×ℝ
def rdot (x y:RVec):ℝ:=x.1*y.1+x.2*y.2
def rsq (x:RVec):ℝ:=rdot x x
def rcross (x y:RVec):ℝ:=x.1*y.2-x.2*y.1

structure OrthoHess where
  xx:ℝ
  xy:ℝ
  yy:ℝ

namespace OrthoHess
def normSq (S:OrthoHess):ℝ:=S.xx^2+2*S.xy^2+S.yy^2
def pair (S:OrthoHess)(x y:RVec):ℝ:=S.xx*x.1*y.1+S.xy*(x.1*y.2+x.2*y.1)+S.yy*x.2*y.2
def inner (S T:OrthoHess):ℝ:=S.xx*T.xx+2*S.xy*T.xy+S.yy*T.yy
def add (S T:OrthoHess):OrthoHess:=⟨S.xx+T.xx,S.xy+T.xy,S.yy+T.yy⟩
def sym (x y:RVec):OrthoHess:=⟨x.1*y.1,(x.1*y.2+x.2*y.1)/2,x.2*y.2⟩
def minusDouble (S T:OrthoHess):OrthoHess:=⟨S.xx-2*T.xx,S.xy-2*T.xy,S.yy-2*T.yy⟩
theorem norm_nonneg (S:OrthoHess):0≤S.normSq:=by unfold normSq;positivity
end OrthoHess

abbrev realWeyl (Λ:ℝ)(x y z:RVec):ℝ:=Λ/3+(rsq x-rsq y+rsq z)/4

def densityHess (Λ:ℝ)(x y z:RVec):OrthoHess:=
  let h:=Λ+(rsq x-rsq y-rsq z)/4
  ⟨-h-(x.1^2+y.1^2+z.1^2)/2,-(x.1*x.2+y.1*y.2+z.1*z.2)/2,
   -h-(x.2^2+y.2^2+z.2^2)/2⟩

/-- The exact combination of the real scalar Bochner identities for
the full gradients of log(UV), log(V/U), and V⁻²dY. -/
def realBarrierRHS (Λ M:ℝ)(x y z:RVec)(S H:OrthoHess):ℝ:=
  let a:=rsq x;let b:=rsq y;let c:=rsq z
  let K:=Λ/3-realWeyl Λ x y z
  let T:=densityHess Λ x y z
  (T.normSq-S.normSq-H.normSq+K*(a-b-c)+T.pair x x+T.pair y y-T.pair z z-
    2*S.pair x y-2*S.pair z z+4*H.pair y z-
    (2*Λ+c+4*b+4*rdot x y)*c)/2+(41/10:ℝ)*M*(2*Λ-2*a)

theorem real_barrier_complete_square (Λ M:ℝ)(x y z:RVec)(S H:OrthoHess):
    let e:=realWeyl Λ x y z
    let a:=rsq x;let b:=rsq y;let c:=rsq z
    let p:=rdot x y;let q:=rdot x z;let r:=rdot y z
    realBarrierRHS Λ M x y z S H=
      4*Λ*e-3*e^2+(2*e-(5/3)*Λ)*c+(5/4)*r^2+q*r-b*c-2*p*c+
      (41/10:ℝ)*M*(2*Λ-2*a)-
      ((S.add (OrthoHess.sym x y) |>.add (OrthoHess.sym z z)).normSq+
       (H.minusDouble (OrthoHess.sym y z)).normSq-q^2/2)/2:=by
  unfold realBarrierRHS densityHess realWeyl rsq rdot OrthoHess.normSq
    OrthoHess.pair OrthoHess.add OrthoHess.sym OrthoHess.minusDouble
  dsimp only
  ring

theorem real_barrier_residual (x y z:RVec):
    (5/4:ℝ)*(rdot y z)^2+rdot x z*rdot y z-rsq y*rsq z-2*rdot x y*rsq z
    ≤(3/4:ℝ)*rsq y*rsq z+rsq x*rsq z:=by
  let q:=rdot x z;let r:=rdot y z
  let a:=rcross x z;let b:=rcross y z
  have X:q^2+a^2=rsq x*rsq z:=by simp [q,a,rdot,rcross,rsq];ring
  have Y:r^2+b^2=rsq y*rsq z:=by simp [r,b,rdot,rcross,rsq];ring
  have E:rdot x y*rsq z=q*r+a*b:=by simp [q,r,a,b,rdot,rcross,rsq];ring
  change (5/4:ℝ)*r^2+q*r-rsq y*rsq z-2*rdot x y*rsq z≤_
  nlinarith only [E,X,Y,sq_nonneg (q+r),sq_nonneg (a+b),sq_nonneg q,sq_nonneg b]

theorem real_barrier_upper {Λ M:ℝ}(Λ0:0<Λ)(M0:0≤M)(x y z:RVec)(S H:OrthoHess)
    (e0:realWeyl Λ x y z≤0)(spin:rsq z≤4*M)
    (trace:H.xx+H.yy=rdot x z+2*rdot y z):
    realBarrierRHS Λ M x y z S H≤
      -3*(realWeyl Λ x y z)^2+(4*Λ-4*M)*realWeyl Λ x y z+(41/5)*M*Λ+12*M^2:=by
  let a:=rsq x;let b:=rsq y;let c:=rsq z;let e:=realWeyl Λ x y z
  have a0:0≤a:=add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have b0:0≤b:=add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have c0:0≤c:=add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have sqS:0≤(S.add (OrthoHess.sym x y) |>.add (OrthoHess.sym z z)).normSq:=OrthoHess.norm_nonneg _
  let R:=H.minusDouble (OrthoHess.sym y z)
  have Rt:R.xx+R.yy=rdot x z:=by
    dsimp [R,OrthoHess.minusDouble,OrthoHess.sym]
    unfold rdot at trace ⊢
    linarith only [trace]
  have normR:(rdot x z)^2/2≤R.normSq:=by
    rw [←Rt];unfold OrthoHess.normSq
    nlinarith only [sq_nonneg (R.xx-R.yy),sq_nonneg R.xy]
  have comp:=real_barrier_complete_square Λ M x y z S H
  have residual:=real_barrier_residual x y z
  change realBarrierRHS Λ M x y z S H=
      4*Λ*e-3*e^2+(2*e-(5/3)*Λ)*c+(5/4)*(rdot y z)^2+rdot x z*rdot y z-b*c-2*rdot x y*c+
      (41/10:ℝ)*M*(2*Λ-2*a)-
      ((S.add (OrthoHess.sym x y) |>.add (OrthoHess.sym z z)).normSq+R.normSq-(rdot x z)^2/2)/2 at comp
  rw [comp]
  have bE:b=a+c+4*Λ/3-4*e:=by unfold b a c e realWeyl;ring
  have B:=congrArg (fun v:ℝ=>v*c) bE
  have ac:=mul_le_mul_of_nonneg_left (show c≤4*M from spin) a0
  have ec:=mul_le_mul_of_nonpos_right (show c≤4*M from spin) e0
  have c2: c^2≤16*M^2:=by
    have E: c^2≤(4*M)^2:=(sq_le_sq₀ c0 (mul_nonneg (by norm_num) M0)).2 spin
    nlinarith only [E]
  have nonneg:0≤Λ*c:=mul_nonneg Λ0.le c0
  have absorb:0≤M*a:=mul_nonneg M0 a0
  change _≤-3*e^2+(4*Λ-4*M)*e+(41/5)*M*Λ+12*M^2
  change (5/4:ℝ)*(rdot y z)^2+rdot x z*rdot y z-b*c-2*rdot x y*c≤(3/4)*b*c+a*c at residual
  nlinarith only [B,ac,ec,c2,nonneg,absorb,sqS,normR,residual]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
