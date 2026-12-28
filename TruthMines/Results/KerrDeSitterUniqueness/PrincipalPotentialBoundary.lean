module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPotentialExtension
import Mathlib.Tactic

/-! # True principal-potential differences at axes and horizons -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

private theorem continuous_variable_integral {X:Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] {F:X×ℝ→ℂ}
    (hF:Continuous F){a b:X→ℝ}(ha:Continuous a)(hb:Continuous b):
    Continuous (fun x=>∫t in a x..b x,F (x,t)):=by
  have dom:Continuous (fun p:X×ℝ=>(p.1,(b p.1-a p.1)*p.2+a p.1)):=
    continuous_fst.prodMk (((hb.comp continuous_fst |>.sub (ha.comp continuous_fst)).mul continuous_snd).add
      (ha.comp continuous_fst))
  have k:=hF.comp dom
  have J:Continuous (fun x:X=>∫t in (0:ℝ)..1,F (x,(b x-a x)*t+a x)):=by
    have J0:=continuous_parametric_integral_of_continuous
      (f:=fun x:X=>fun t:ℝ=>F (x,(b x-a x)*t+a x)) k (isCompact_Icc (a:=0) (b:=1))
      (μ:=volume)
    convert J0 using 1
    funext x
    rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),integral_Icc_eq_integral_Ioc]
  convert (hb.sub ha).smul J using 1
  funext x
  symm
  simpa using (intervalIntegral.smul_integral_comp_mul_add (fun t=>F (x,t))
    (a:=0) (b:=1) (b x-a x) (a x))

def clamp (x:ℝ):ℝ:=max 0 (min Real.pi x)

private theorem clamp_cont:Continuous clamp:=continuous_const.max (continuous_const.min continuous_id)

private theorem clamp_mem (x:ℝ):clamp x∈Icc 0 Real.pi:=
  ⟨le_max_left _ _,max_le Real.pi_pos.le (min_le_left _ _)⟩

private theorem clamp_eq {x:ℝ}(hx:x∈Icc 0 Real.pi):clamp x=x:=by
  unfold clamp
  rw [min_eq_right hx.2,max_eq_right hx.1]

def clampRect (p:OrbitPlane):OrbitPlane:=(clamp p.1,clamp p.2)

private theorem clampRect_cont:Continuous clampRect:=
  (clamp_cont.comp continuous_fst).prodMk (clamp_cont.comp continuous_snd)

private theorem clampRect_mem (p:OrbitPlane):clampRect p∈closedOrbitRect2:=
  ⟨clamp_mem p.1,clamp_mem p.2⟩

private theorem clampRect_eq {p:OrbitPlane}(hp:p∈closedOrbitRect2):clampRect p=p:=by
  exact Prod.ext (clamp_eq hp.1) (clamp_eq hp.2)

private theorem closed_mem {p:OrbitPlane}(hp:p∈Exterior):p∈closedOrbitRect2:=
  ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩

private theorem interior_segment {a b:ℝ}(ha:a∈Ioo 0 Real.pi)(hb:b∈Ioo 0 Real.pi):
    uIcc a b⊆Ioo 0 Real.pi:=by
  intro x hx
  exact ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hx.1,lt_of_le_of_lt hx.2 (max_lt ha.2 hb.2)⟩

private theorem closed_segment {a b:ℝ}(ha:a∈Icc 0 Real.pi)(hb:b∈Icc 0 Real.pi):
    uIcc a b⊆Icc 0 Real.pi:=by
  intro x hx
  exact ⟨(le_min ha.1 hb.1).trans hx.1,hx.2.trans (max_le ha.2 hb.2)⟩

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

def gx (p:OrbitPlane):ℂ:=(S.μ:ℂ)*Q.X S P (clampRect p)
def gy (p:OrbitPlane):ℂ:=Q.Y S P (clampRect p)

private theorem gx_cont:Continuous (Q.gx S P):=
  continuous_const.mul ((Q.continuous_gradients S P).1.comp_continuous clampRect_cont clampRect_mem)

private theorem gy_cont:Continuous (Q.gy S P):=
  (Q.continuous_gradients S P).2.comp_continuous clampRect_cont clampRect_mem

private theorem gx_eq {p:OrbitPlane}(hp:p∈closedOrbitRect2):
    Q.gx S P p=(S.μ:ℂ)*Q.X S P p:=by
  unfold gx
  rw [clampRect_eq hp]

private theorem gy_eq {p:OrbitPlane}(hp:p∈closedOrbitRect2):
    Q.gy S P p=Q.Y S P p:=by
  unfold gy
  rw [clampRect_eq hp]

def ix (p:ℝ×ℝ×ℝ):ℂ:=∫t in p.1..p.2.1,Q.gx S P (t,p.2.2)
def iy (p:ℝ×ℝ×ℝ):ℂ:=∫t in p.1..p.2.1,Q.gy S P (p.2.2,t)

private theorem ix_cont:Continuous (Q.ix S P):=by
  have e:Continuous (fun p:(ℝ×ℝ×ℝ)×ℝ=>(p.2,p.1.2.2)):=by fun_prop
  change Continuous (fun p:ℝ×ℝ×ℝ=>∫ t in p.1..p.2.1,Q.gx S P (t,p.2.2))
  exact continuous_variable_integral (X:=ℝ×ℝ×ℝ) (F:=fun p: (ℝ×ℝ×ℝ)×ℝ=>Q.gx S P (p.2,p.1.2.2))
    ((Q.gx_cont S P).comp e) (a:=fun p=>p.1) (b:=fun p=>p.2.1) continuous_fst (continuous_fst.comp continuous_snd)

private theorem iy_cont:Continuous (Q.iy S P):=by
  have e:Continuous (fun p:(ℝ×ℝ×ℝ)×ℝ=>(p.1.2.2,p.2)):=by fun_prop
  change Continuous (fun p:ℝ×ℝ×ℝ=>∫ t in p.1..p.2.1,Q.gy S P (p.2.2,t))
  exact continuous_variable_integral (X:=ℝ×ℝ×ℝ) (F:=fun p: (ℝ×ℝ×ℝ)×ℝ=>Q.gy S P (p.1.2.2,p.2))
    ((Q.gy_cont S P).comp e) (a:=fun p=>p.1) (b:=fun p=>p.2.1) continuous_fst (continuous_fst.comp continuous_snd)

private theorem ix_interior {a b y:ℝ}(ha:a∈Ioo 0 Real.pi)(hb:b∈Ioo 0 Real.pi)(hy:y∈Ioo 0 Real.pi):
    Q.ix S P (a,b,y)=Q.phi (b,y)-Q.phi (a,y):=by
  unfold ix
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>Q.phi (t,y))
  · intro t ht
    have tp: (t,y)∈Exterior:=⟨interior_segment ha hb ht,hy⟩
    rw [Q.gx_eq S P (closed_mem tp)]
    exact Q.sliceX S P t y tp
  · exact ((Q.gx_cont S P).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

private theorem iy_interior {a b x:ℝ}(ha:a∈Ioo 0 Real.pi)(hb:b∈Ioo 0 Real.pi)(hx:x∈Ioo 0 Real.pi):
    Q.iy S P (a,b,x)=Q.phi (x,b)-Q.phi (x,a):=by
  unfold iy
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>Q.phi (x,t))
  · intro t ht
    have tp: (x,t)∈Exterior:=⟨hx,interior_segment ha hb ht⟩
    rw [Q.gy_eq S P (closed_mem tp)]
    exact Q.sliceY S P x t tp
  · exact ((Q.gy_cont S P).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

/-- The unique continuous extension on the closed rectangle, built
by integrating continuous, clamped actual gradient fields. -/
def boundaryPhi (p:OrbitPlane):ℂ:=
  Q.phi (Real.pi/2,Real.pi/2)+Q.ix S P (Real.pi/2,p.1,Real.pi/2)+Q.iy S P (Real.pi/2,p.2,p.1)

theorem boundaryPhi_cont:Continuous (Q.boundaryPhi S P):=by
  have a:Continuous (fun p:OrbitPlane=>(Real.pi/2,p.1,Real.pi/2)):=by fun_prop
  have b:Continuous (fun p:OrbitPlane=>(Real.pi/2,p.2,p.1)):=by fun_prop
  have c:Continuous (fun _:OrbitPlane=>Q.phi (Real.pi/2,Real.pi/2)):=continuous_const
  exact (c.add ((Q.ix_cont S P).comp a)).add ((Q.iy_cont S P).comp b)

theorem boundaryPhi_eq {p:OrbitPlane}(hp:p∈Exterior):Q.boundaryPhi S P p=Q.phi p:=by
  have h:Real.pi/2∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  unfold boundaryPhi
  rw [Q.ix_interior S P h hp.1 h,Q.iy_interior S P h hp.2 hp.1]
  ring

private theorem dense_triple {A:Set (ℝ×ℝ×ℝ)} (hA:IsClosed A)
    (h:(Ioo 0 Real.pi ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi))⊆A):
    (Icc 0 Real.pi ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 Real.pi))⊆A:=by
  have hh:=hA.closure_subset_iff.mpr h
  have z:(0:ℝ)≠Real.pi:=by linarith [Real.pi_pos]
  simpa only [closure_prod_eq,closure_Ioo z] using hh

theorem boundaryPhi_x {a b y:ℝ}(ha:a∈Icc 0 Real.pi)(hb:b∈Icc 0 Real.pi)(hy:y∈Icc 0 Real.pi):
    Q.boundaryPhi S P (b,y)-Q.boundaryPhi S P (a,y)=
      ∫t in a..b,(S.μ:ℂ)*Q.X S P (t,y):=by
  let A: Set (ℝ×ℝ×ℝ):={p|Q.boundaryPhi S P (p.2.1,p.2.2)-
    Q.boundaryPhi S P (p.1,p.2.2)=Q.ix S P p}
  have hA:IsClosed A:=isClosed_eq
    (((Q.boundaryPhi_cont S P).comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))).sub
      ((Q.boundaryPhi_cont S P).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    (Q.ix_cont S P)
  have sub:(Ioo 0 Real.pi ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi))⊆A:=by
    intro p hp
    change Q.boundaryPhi S P (p.2.1,p.2.2)-Q.boundaryPhi S P (p.1,p.2.2)=Q.ix S P p
    rw [Q.boundaryPhi_eq S P (p:=(p.2.1,p.2.2)) ⟨hp.2.1,hp.2.2⟩,
      Q.boundaryPhi_eq S P (p:=(p.1,p.2.2)) ⟨hp.1,hp.2.2⟩]
    exact (Q.ix_interior S P hp.1 hp.2.1 hp.2.2).symm
  have hh:=dense_triple hA sub (show (a,b,y)∈Icc 0 Real.pi ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 Real.pi) from ⟨ha,hb,hy⟩)
  change Q.boundaryPhi S P (b,y)-Q.boundaryPhi S P (a,y)=Q.ix S P (a,b,y) at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro t ht
  exact Q.gx_eq S P ⟨closed_segment ha hb ht,hy⟩

theorem boundaryPhi_y {a b x:ℝ}(ha:a∈Icc 0 Real.pi)(hb:b∈Icc 0 Real.pi)(hx:x∈Icc 0 Real.pi):
    Q.boundaryPhi S P (x,b)-Q.boundaryPhi S P (x,a)=
      ∫t in a..b,Q.Y S P (x,t):=by
  let A: Set (ℝ×ℝ×ℝ):={p|Q.boundaryPhi S P (p.2.2,p.2.1)-
    Q.boundaryPhi S P (p.2.2,p.1)=Q.iy S P p}
  have hA:IsClosed A:=isClosed_eq
    (((Q.boundaryPhi_cont S P).comp ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))).sub
      ((Q.boundaryPhi_cont S P).comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
    (Q.iy_cont S P)
  have sub:(Ioo 0 Real.pi ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi))⊆A:=by
    intro p hp
    change Q.boundaryPhi S P (p.2.2,p.2.1)-Q.boundaryPhi S P (p.2.2,p.1)=Q.iy S P p
    rw [Q.boundaryPhi_eq S P (p:=(p.2.2,p.2.1)) ⟨hp.2.2,hp.2.1⟩,
      Q.boundaryPhi_eq S P (p:=(p.2.2,p.1)) ⟨hp.2.2,hp.1⟩]
    exact (Q.iy_interior S P hp.1 hp.2.1 hp.2.2).symm
  have hh:=dense_triple hA sub (show (a,b,x)∈Icc 0 Real.pi ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 Real.pi) from ⟨ha,hb,hx⟩)
  change Q.boundaryPhi S P (x,b)-Q.boundaryPhi S P (x,a)=Q.iy S P (a,b,x) at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro t ht
  exact Q.gy_eq S P ⟨hx,closed_segment ha hb ht⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
