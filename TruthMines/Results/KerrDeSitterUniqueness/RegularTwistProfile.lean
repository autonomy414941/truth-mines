/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.TwistReflection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Global regular profiles of the actual reflected geometry

The normalized twist has the fourth-order axial factor after subtraction
of its fixed-charge cubic cosine profile. This proves the true smooth,
even extension at all four corners required by the ordinary Hölder
formulation, not merely an estimate away from the axes. The sign of the
reference twist follows the orientation of `GlobalTwist`. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem GlobalTwist.reflectY {S:Space} (T:GlobalTwist S) (x y:ℝ):
    T.Y (x,-y)=T.Y (x,y):=by
  let F:=fun t:ℝ=>T.Y (x,-t)-T.Y (x,t)
  have df(t:ℝ):HasDerivAt F 0 t:=by
    have L:HasDerivAt (fun s:ℝ=>T.Y (x,-s)) (orbD 1 T.Y (x,-t)*(-1)) t:=
      (sliceY_hasDeriv T.smooth x (-t)).comp t ((hasDerivAt_id t).neg)
    have E:orbD 1 T.Y (x,-t)=(-1)*orbD 1 T.Y (x,t):=by
      rw [T.dy,T.dy,(twistY_signed S).signY]
    have H:=L.sub (sliceY_hasDeriv T.smooth x t)
    rw [E] at H
    convert H using 1
    ring
  have H:F y=F 0:=is_const_of_deriv_eq_zero
    (fun t=>(df t).differentiableAt) (fun t=>(df t).deriv) y 0
  dsimp [F] at H
  simpa only [neg_zero,sub_self,sub_eq_zero] using H

theorem GlobalTwist.reflectTop {S:Space} (T:GlobalTwist S) (x y:ℝ):
    T.Y (x,2*Real.pi-y)=T.Y (x,y):=by
  let F:=fun t:ℝ=>T.Y (x,2*Real.pi-t)-T.Y (x,t)
  have df(t:ℝ):HasDerivAt F 0 t:=by
    have h:HasDerivAt (fun s:ℝ=>2*Real.pi-s) (-1) t:=by
      simpa only [id_eq] using (hasDerivAt_id t).const_sub (2*Real.pi)
    have L:HasDerivAt (fun s:ℝ=>T.Y (x,2*Real.pi-s))
        (orbD 1 T.Y (x,2*Real.pi-t)*(-1)) t:=
      (sliceY_hasDeriv T.smooth x (2*Real.pi-t)).comp t h
    have E:orbD 1 T.Y (x,2*Real.pi-t)=(-1)*orbD 1 T.Y (x,t):=by
      rw [T.dy,T.dy]
      have H:twistY S (x,(-t)+2*Real.pi)=twistY S (x,-t):=by
        have H:twistY S ((x,-t)+(0,2*Real.pi))=twistY S (x,-t):=(twistY_signed S).py (x,-t)
        simpa only [Prod.mk_add_mk,add_zero] using H
      rw [show 2*Real.pi-t=(-t)+2*Real.pi by ring,H,(twistY_signed S).signY]
    have H:=L.sub (sliceY_hasDeriv T.smooth x t)
    rw [E] at H
    convert H using 1
    ring
  have H:F y=F Real.pi:=is_const_of_deriv_eq_zero
    (fun t=>(df t).differentiableAt) (fun t=>(df t).deriv) y Real.pi
  dsimp [F] at H
  rw [show 2*Real.pi-Real.pi=Real.pi by ring,sub_self] at H
  exact sub_eq_zero.mp H

theorem GlobalTwist.reflected {S:Space} (T:GlobalTwist S):IsReflectedEven2D T.Y :=
  fun x y=>⟨T.reflectX x y,T.reflectRight x y,T.reflectY x y,T.reflectTop x y⟩

/-- Reference twist running from `-4J` to `4J` in the native orientation. -/
def referenceTwist (J:ℝ) (p:OrbitPlane):ℝ :=
  -2*J*Real.cos p.2*(3-(Real.cos p.2)^2)

theorem referenceTwist_smooth (J:ℝ):ContDiff ℝ ∞ (referenceTwist J):=by
  unfold referenceTwist
  fun_prop

theorem referenceTwist_reflected (J:ℝ):IsReflectedEven2D (referenceTwist J):=by
  intro x y
  simp [referenceTwist,Real.cos_sub]

theorem referenceTwist_y (J:ℝ) (p:OrbitPlane):
    orbD 1 (referenceTwist J) p=6*J*(Real.sin p.2)^3:=by
  have h1:HasDerivAt (fun t:ℝ=>-2*J*Real.cos t) (-2*J*(-Real.sin p.2)) p.2 :=
    (Real.hasDerivAt_cos p.2).const_mul (-2*J)
  have h2:=((Real.hasDerivAt_cos p.2).pow 2).const_sub 3
  have H:HasDerivAt (fun t=>referenceTwist J (p.1,t)) _ p.2:=h1.mul h2
  have E:orbD 1 (referenceTwist J) p=_:= (sliceY_hasDeriv (referenceTwist_smooth J) p.1 p.2).unique H
  rw [E]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination (-6*J*Real.sin p.2)*(Real.sin_sq_add_cos_sq p.2)

private theorem sine_nonzero_dense : Dense {t:ℝ | Real.sin t≠0}:=by
  intro t
  change t∈closure {z:ℝ|Real.sin z≠0}
  rw [show {z:ℝ|Real.sin z≠0}=({z:ℝ|Real.sin z=0})ᶜ from rfl,closure_compl]
  intro ht
  have hn:=mem_interior_iff_mem_nhds.mp ht
  have H:(fun _ :ℝ=>0)=ᶠ[𝓝 t] Real.sin := by
    filter_upwards [hn] with z hz
    exact Eq.symm hz
  have hy:Real.sin t=0 := (show t∈{z:ℝ|Real.sin z=0} from mem_of_mem_nhds hn)
  have hc:Real.cos t=0:=
    ((Real.hasDerivAt_sin t).congr_of_eventuallyEq H).unique (hasDerivAt_const t (0:ℝ))
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem eq_all_y {f g:OrbitPlane→ℝ} (hf:Continuous f) (hg:Continuous g)
    (h:∀p,Real.sin p.2≠0→f p=g p) (p:OrbitPlane):f p=g p:=by
  have E:EqOn (fun y=>f (p.1,y)) (fun y=>g (p.1,y)) {y:ℝ|Real.sin y≠0}:=
    fun y hy=>h (p.1,y) hy
  have H:=E.closure (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id))
  exact H (sine_nonzero_dense p.2)

private theorem periodic_axis_zero {f:OrbitPlane→ℝ} (h:IsReflectedEven2D f)
    (h0:∀x,f (x,0)=0) (hπ:∀x,f (x,Real.pi)=0) (p:OrbitPlane)
    (hs:Real.sin p.2=0):f p=0:=by
  have hp:Function.Periodic (fun y=>f (p.1,y)) (2*Real.pi):=
    two_reflections_periodic (fun y=>(h p.1 y).2.2.1) (fun y=>(h p.1 y).2.2.2)
  obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp hs
  have en:n=2*(n/2)∨n=2*(n/2)+1:=by omega
  rcases en with e|e
  · have d:p.2=0+(n/2:ℤ)*(2*Real.pi):=by
      rw [←hn]
      rw [show (n:ℝ)=2*((n/2:ℤ):ℝ) by exact_mod_cast e]
      ring
    change f (p.1,p.2)=0
    rw [d]
    exact (hp.int_mul (n/2) 0).trans (h0 p.1)
  · have d:p.2=Real.pi+(n/2:ℤ)*(2*Real.pi):=by
      rw [←hn]
      rw [show (n:ℝ)=2*((n/2:ℤ):ℝ)+1 by exact_mod_cast e]
      ring
    change f (p.1,p.2)=0
    rw [d]
    exact (hp.int_mul (n/2) Real.pi).trans (hπ p.1)

/-- If the derivative has a cubic sine factor, each of the first
three successive sine quotients also vanishes on the polar axes. -/
private theorem fourth_factor_step {f A G:OrbitPlane→ℝ} {n:ℕ}
    (hn:0<n) (hN:n≤3) (fs:ContDiff ℝ ∞ f) (As:ContDiff ℝ ∞ A)
    (Gs:ContDiff ℝ ∞ G) (eq:∀p,f p=(Real.sin p.2)^n*A p)
    (dy:∀p,orbD 1 f p=(Real.sin p.2)^3*G p):
    ∃ B:OrbitPlane→ℝ,ContDiff ℝ ∞ B∧∀p,f p=(Real.sin p.2)^(n+1)*B p:=by
  have F(p:OrbitPlane):
      (n:ℝ)*Real.cos p.2*A p+Real.sin p.2*orbD 1 A p =
      (Real.sin p.2)^(4-n)*G p:=by
    refine eq_all_y
      (f:=fun q=>(n:ℝ)*Real.cos q.2*A q+Real.sin q.2*orbD 1 A q)
      (g:=fun q=>(Real.sin q.2)^(4-n)*G q) ?_ ?_ ?_ p
    · exact ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).mul As.continuous).add
        ((Real.continuous_sin.comp continuous_snd).mul (orbD_smooth As 1).continuous)
    · exact ((Real.continuous_sin.comp continuous_snd).pow _).mul Gs.continuous
    ·
      intro q hq
      have EE:(fun y=>f (q.1,y))=fun y=>Real.sin y^n*A (q.1,y):=funext (fun y=>eq (q.1,y))
      have H:=sliceY_hasDeriv fs q.1 q.2
      rw [EE] at H
      have HH:=H.unique (((Real.hasDerivAt_sin q.2).pow n).mul (sliceY_hasDeriv As q.1 q.2))
      rw [dy] at HH
      change Real.sin q.2^3*G q = (n:ℝ)*Real.sin q.2^(n-1)*Real.cos q.2*A q + Real.sin q.2^n*orbD 1 A q at HH
      have e1:(Real.sin q.2)^n=(Real.sin q.2)^(n-1)*Real.sin q.2:=by
        rw [←pow_succ,show n-1+1=n by omega]
      have e2:(Real.sin q.2)^3=(Real.sin q.2)^(n-1)*(Real.sin q.2)^(4-n):=by
        rw [←pow_add,show n-1+(4-n)=3 by omega]
      rw [e1,e2] at HH
      apply mul_left_cancel₀ (pow_ne_zero (n-1) hq)
      linear_combination -HH
  have az(p:OrbitPlane)(hs:Real.sin p.2=0):A p=0:=by
    have H:=F p
    have e:0<4-n:=by omega
    rw [hs,zero_pow e.ne',zero_mul,zero_mul,add_zero] at H
    have hc:Real.cos p.2≠0:=by
      intro h
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (by exact_mod_cast hn.ne') hc)
  obtain ⟨B,Bs,be⟩:=smooth_divideY As az
  refine ⟨B,Bs,fun p=>?_⟩
  rw [eq p,be p,pow_succ]
  ring

theorem GlobalTwist.exists_regularProfile {S:Space} (T:GlobalTwist S):
    ∃ W:OrbitPlane→ℝ,ContDiff ℝ ∞ W∧IsReflectedEven2D W∧
      ∀p,T.Y p=referenceTwist T.J p+(Real.sin p.2)^4*W p:=by
  let f:=fun p=>T.Y p-referenceTwist T.J p
  have fs:ContDiff ℝ ∞ f:=T.smooth.sub (referenceTwist_smooth _)
  have fr:IsReflectedEven2D f:=by
    intro x y
    have A:=T.reflected x y
    have B:=referenceTwist_reflected T.J x y
    dsimp [f]
    rw [A.1,A.2.1,A.2.2.1,A.2.2.2,B.1,B.2.1,B.2.2.1,B.2.2.2]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have f0(x:ℝ):f (x,0)=0:=by dsimp [f,referenceTwist];rw [T.axisLeft];simp;ring
  have fπ(x:ℝ):f (x,Real.pi)=0:=by dsimp [f,referenceTwist];rw [T.axisRight];simp;ring
  let G:=fun p=>S.v₀ p^2*jY S p-6*T.J
  have Gs:ContDiff ℝ ∞ G:=((S.v₀_smooth.pow 2).mul (jY_signed S).smooth).sub contDiff_const
  have dy(p:OrbitPlane):orbD 1 f p=(Real.sin p.2)^3*G p:=by
    unfold f
    rw [orbD_sub T.smooth (referenceTwist_smooth _),T.dy,referenceTwist_y]
    unfold G twistY TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    ring
  obtain ⟨A,As,ae⟩:=smooth_divideY fs (periodic_axis_zero fr f0 fπ)
  have a1(p:OrbitPlane):f p=(Real.sin p.2)^1*A p:=by simpa only [pow_one] using ae p
  obtain ⟨A2,A2s,e2⟩:=fourth_factor_step (n:=1) (by decide) (by decide) fs As Gs a1 dy
  obtain ⟨A3,A3s,e3⟩:=fourth_factor_step (n:=2) (by decide) (by decide) fs A2s Gs e2 dy
  obtain ⟨W,Ws,e4⟩:=fourth_factor_step (n:=3) (by decide) (by decide) fs A3s Gs e3 dy
  have wref:IsReflectedEven2D W:=by
    intro x y
    have leftX (q:OrbitPlane)(hq:Real.sin q.2≠0):W (-q.1,q.2)=W q:=by
      have E: f (-q.1,q.2)=f q:=(fr q.1 q.2).1
      rw [e4,e4] at E
      exact mul_left_cancel₀ (pow_ne_zero 4 hq) E
    have rightX (q:OrbitPlane)(hq:Real.sin q.2≠0):W (2*Real.pi-q.1,q.2)=W q:=by
      have E:f (2*Real.pi-q.1,q.2)=f q:=(fr q.1 q.2).2.1
      rw [e4,e4] at E
      exact mul_left_cancel₀ (pow_ne_zero 4 hq) E
    have leftY (q:OrbitPlane)(hq:Real.sin q.2≠0):W (q.1,-q.2)=W q:=by
      have E:f (q.1,-q.2)=f q:=(fr q.1 q.2).2.2.1
      rw [e4,e4,Real.sin_neg,neg_pow] at E
      norm_num at E
      exact E.resolve_right hq
    have rightY (q:OrbitPlane)(hq:Real.sin q.2≠0):W (q.1,2*Real.pi-q.2)=W q:=by
      have E:f (q.1,2*Real.pi-q.2)=f q:=(fr q.1 q.2).2.2.2
      rw [e4,e4,Real.sin_two_pi_sub,neg_pow] at E
      norm_num at E
      exact E.resolve_right hq
    exact ⟨eq_all_y (Ws.continuous.comp (continuous_fst.neg.prodMk continuous_snd)) Ws.continuous leftX (x,y),
      eq_all_y (Ws.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)) Ws.continuous rightX (x,y),
      eq_all_y (Ws.continuous.comp (continuous_fst.prodMk continuous_snd.neg)) Ws.continuous leftY (x,y),
      eq_all_y (Ws.continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))) Ws.continuous rightY (x,y)⟩
  refine ⟨W,Ws,wref,fun p=>?_⟩
  have H:=e4 p
  dsimp [f] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
