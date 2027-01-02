/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonJacobiKernel
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxisProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
import Mathlib.Tactic

/-! # Regular graph equation starting from a marginal horizon

Use the original conformal coordinates, with the signed inward
displacement r = μ |x-x_H|. The physical normal graph speed is
exp(a) r_τ/sqrt(1+r_y²). Surface gravity constancy and the actual
reflection imply U exp(-a) = r(κ+r² C); therefore substituting
r=t v and τ=log(t)/κ gives a regular equation v_t=t G, without
any division by t in its coefficients. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def horizonInwardSign (x:ℝ):ℝ:=if x=0 then 1 else -1

theorem horizonInwardSign_sq (x:ℝ):horizonInwardSign x^2=1:=by
  unfold horizonInwardSign;split <;> norm_num

def marginalGraphPoint (S:Space)(x:ℝ)(y r:ℝ):OrbitPlane:=
  (x+horizonInwardSign x*r/S.μ,y)

def marginalLapseFactor (S:Space)(x:ℝ)(q:OrbitPlane):ℝ:=
  signedSineAxisFactor (q.2/S.μ)*surfaceGravityProfile S (marginalGraphPoint S x q.1 q.2)

def marginalKappa (S:Space)(x:ℝ):ℝ:=surfaceGravityProfile S (x,0)

theorem marginalKappa_pos (S:Space)(x:ℝ):0<marginalKappa S x:=surfaceGravityProfile_pos S _

theorem marginalLapseFactor_smooth (S:Space)(x:ℝ):
    ContDiff ℝ ∞ (marginalLapseFactor S x):=
  (signedSineAxisFactor_smooth.comp (contDiff_snd.div_const _)).mul
    ((surfaceGravityProfile_smooth S).comp
      ((contDiff_const.add ((contDiff_const.mul contDiff_snd).div_const _)).prodMk contDiff_fst))

private theorem surfaceGravity_y_reflect (S:Space)(x y:ℝ):
    surfaceGravityProfile S (x,-y)=surfaceGravityProfile S (x,y) ∧
      surfaceGravityProfile S (x,2*Real.pi-y)=surfaceGravityProfile S (x,y):=by
  unfold surfaceGravityProfile
  rw [(S.u₀_reflected x y).2.2.1,(S.a_reflected x y).2.2.1,
    (S.u₀_reflected x y).2.2.2,(S.a_reflected x y).2.2.2]
  exact ⟨rfl,rfl⟩

theorem marginalLapseFactor_zero (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)(y:ℝ):
    marginalLapseFactor S x (y,0)=marginalKappa S x:=by
  obtain ⟨z,hz,e⟩:=reflected_fold (f:=fun t=>surfaceGravityProfile S (x,t))
    (fun t=>(surfaceGravity_y_reflect S x t).1) (fun t=>(surfaceGravity_y_reflect S x t).2) y
  unfold marginalLapseFactor marginalGraphPoint marginalKappa
  simp only [mul_zero,zero_div,add_zero,signedSineAxisFactor_zero,one_mul]
  exact e.symm.trans (horizon_surfaceGravity_constant S hx hz)

theorem marginalLapseFactor_even (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)(y r:ℝ):
    marginalLapseFactor S x (y,-r)=marginalLapseFactor S x (y,r):=by
  have E: signedSineAxisFactor (-r/S.μ)=signedSineAxisFactor (r/S.μ):=by
    rw [neg_div]
    exact signedSineAxisFactor_even _
  unfold marginalLapseFactor
  rw [E]
  congr 1
  rcases hx with h|h
  · subst x
    simp [marginalGraphPoint,horizonInwardSign,neg_div,surfaceGravityProfile,
      (S.u₀_reflected (r/S.μ) y).1,(S.a_reflected (r/S.μ) y).1]
  · subst x
    have x0:Real.pi≠0:=Real.pi_pos.ne'
    unfold marginalGraphPoint
    simp only [horizonInwardSign,x0,ite_false,neg_mul,one_mul,neg_neg]
    have H:Real.pi+r/S.μ=2*Real.pi-(Real.pi+ -r/S.μ):=by ring
    rw [H]
    unfold surfaceGravityProfile
    rw [(S.u₀_reflected (Real.pi+ -r/S.μ) y).2.1,(S.a_reflected (Real.pi+ -r/S.μ) y).2.1]

theorem marginalLapseFactor_reflectY (S:Space)(x y r:ℝ):
    marginalLapseFactor S x (-y,r)=marginalLapseFactor S x (y,r) ∧
      marginalLapseFactor S x (2*Real.pi-y,r)=marginalLapseFactor S x (y,r):=by
  unfold marginalLapseFactor marginalGraphPoint
  rw [(surfaceGravity_y_reflect S (x+horizonInwardSign x*r/S.μ) y).1,
    (surfaceGravity_y_reflect S (x+horizonInwardSign x*r/S.μ) y).2]
  exact ⟨rfl,rfl⟩

theorem marginalLapse_factor_literal (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)(y r:ℝ):
    S.U (marginalGraphPoint S x y r)*Real.exp (-S.a (marginalGraphPoint S x y r)) =
      r*marginalLapseFactor S x (y,r):=by
  have sine:Real.sin (marginalGraphPoint S x y r).1=Real.sin (r/S.μ):=by
    rcases hx with h|h
    · subst x;simp [marginalGraphPoint,horizonInwardSign]
    · subst x
      simp only [marginalGraphPoint,horizonInwardSign,Real.pi_pos.ne',ite_false,neg_mul,one_mul,neg_div]
      rw [show Real.pi+ -(r/S.μ)=Real.pi-r/S.μ by ring,Real.sin_pi_sub]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  rw [sine,signedSineAxisFactor_identity]
  unfold marginalLapseFactor surfaceGravityProfile
  dsimp only
  ring

/-- The actual even smooth coefficient after cancellation of the
linear lapse term. The second division uses the true vanishing
derivative at the reflected horizon. -/
theorem exists_marginalLapseQuadratic (S:Space){x:ℝ}(hx:x=0∨x=Real.pi):
    ∃ C:OrbitPlane→ℝ,ContDiff ℝ ∞ C ∧
      (∀ y r,marginalLapseFactor S x (y,r)=marginalKappa S x+r^2*C (y,r)) ∧
      (∀ y r,C (-y,r)=C (y,r)) ∧
      (∀ y r,C (2*Real.pi-y,r)=C (y,r)) := by
  let f:=fun q=>marginalLapseFactor S x q-marginalKappa S x
  have fs:ContDiff ℝ ∞ f:=(marginalLapseFactor_smooth S x).sub contDiff_const
  have f0:∀ y,f (y,0)=0:=fun y=>sub_eq_zero.mpr (marginalLapseFactor_zero S hx y)
  have f01:∀ y,orbitD 1 f (y,0)=0:=by
    intro y
    have df:=sliceY_hasDeriv fs y 0
    have H:HasDerivAt (fun r=>f (y,-r)) (-orbitD 1 f (y,0)) 0:=by
      have df0:HasDerivAt (fun z=>f (y,z)) (orbD 1 f (y,0)) (-0):=by simpa only [neg_zero] using df
      convert df0.comp 0 (hasDerivAt_neg (0:ℝ)) using 1 <;> first | rfl | ring
    have E: (fun r=>f (y,-r))=fun r=>f (y,r):=funext fun r=>
      congrArg (fun v=>v-marginalKappa S x) (marginalLapseFactor_even S hx y r)
    rw [E] at H
    have D:=H.unique df
    linarith
  obtain ⟨A,As,Ae,Az⟩:=smooth_transverse_division fs f0
  have a0:∀ y,A (y,0)=0:=fun y=>(Az y).trans (f01 y)
  obtain ⟨C,Cs,Ce,_⟩:=smooth_transverse_division As a0
  have E(y r:ℝ):marginalLapseFactor S x (y,r)=marginalKappa S x+r^2*C (y,r):=by
    have h:=Ae (y,r)
    change marginalLapseFactor S x (y,r)-marginalKappa S x=r*A (y,r) at h
    rw [Ce (y,r)] at h
    dsimp only at h
    linarith only [h,show r*(r*C (y,r))=r^2*C (y,r) by ring]
  refine ⟨C,Cs,E,?_,?_⟩
  · intro y r
    have E0:EqOn (fun t=>C (-y,t)) (fun t=>C (y,t)) ({0}ᶜ:Set ℝ):=by
      intro t ht
      have H: t^2*C (-y,t)=t^2*C (y,t):=by
        linarith only [E (-y) t,E y t,(marginalLapseFactor_reflectY S x y t).1]
      exact mul_left_cancel₀ (pow_ne_zero _ ht) H
    have L:=E0.of_subset_closure
      (Cs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (Cs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (subset_univ _) (by rw [closure_compl_singleton])
    exact L (mem_univ r)
  · intro y r
    have E0:EqOn (fun t=>C (2*Real.pi-y,t)) (fun t=>C (y,t)) ({0}ᶜ:Set ℝ):=by
      intro t ht
      have H:t^2*C (2*Real.pi-y,t)=t^2*C (y,t):=by
        linarith only [E (2*Real.pi-y) t,E y t,(marginalLapseFactor_reflectY S x y t).2]
      exact mul_left_cancel₀ (pow_ne_zero _ ht) H
    have L:=E0.of_subset_closure
      (Cs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (Cs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (subset_univ _) (by rw [closure_compl_singleton])
    exact L (mem_univ r)

/-- The regularized graph equation in the scaled inward coordinate
r=t v; the arguments are time, polar angle, value and polar slope. -/
def marginalGraphG (S:Space)(x:ℝ)(C:OrbitPlane→ℝ)(t y v p:ℝ):ℝ:=
  v*p^2/(1+Real.sqrt (1+t^2*p^2))+
    v^3*C (y,t*v)/marginalKappa S x*Real.sqrt (1+t^2*p^2)

theorem marginalGraphG_smooth (S:Space)(x:ℝ){C:OrbitPlane→ℝ}(Cs:ContDiff ℝ ∞ C):
    ContDiff ℝ ∞ (fun q:ℝ×ℝ×ℝ×ℝ=>marginalGraphG S x C q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let t:ℝ×ℝ×ℝ×ℝ→ℝ:=Prod.fst
  let y:ℝ×ℝ×ℝ×ℝ→ℝ:=fun q=>q.2.1
  let v:ℝ×ℝ×ℝ×ℝ→ℝ:=fun q=>q.2.2.1
  let p:ℝ×ℝ×ℝ×ℝ→ℝ:=fun q=>q.2.2.2
  have ts:ContDiff ℝ ∞ t:=contDiff_fst
  have ys:ContDiff ℝ ∞ y:=contDiff_fst.comp contDiff_snd
  have vs:ContDiff ℝ ∞ v:=contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have ps:ContDiff ℝ ∞ p:=contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have h:ContDiff ℝ ∞ (fun q=>Real.sqrt (1+t q^2*p q^2)):=
    (contDiff_const.add ((ts.pow 2).mul (ps.pow 2))).sqrt (fun q=>by positivity)
  exact (((vs.mul (ps.pow 2)).div (contDiff_const.add h) (fun q=>by positivity))).add
    ((((vs.pow 3).mul (Cs.comp (ys.prodMk (ts.mul vs)))).div_const _).mul h)

theorem marginalGraphG_reflectY (S:Space)(x:ℝ){C:OrbitPlane→ℝ}
    (C0:∀ y r,C (-y,r)=C (y,r))(Cπ:∀ y r,C (2*Real.pi-y,r)=C (y,r))
    (t y v p:ℝ):
    marginalGraphG S x C t (-y) v (-p)=marginalGraphG S x C t y v p ∧
    marginalGraphG S x C t (2*Real.pi-y) v (-p)=marginalGraphG S x C t y v p:=by
  unfold marginalGraphG
  rw [C0,Cπ,neg_sq]
  exact ⟨rfl,rfl⟩

/-- Exact graph speed identity from the regular right-hand side. -/
theorem marginalGraphG_physical (S:Space){x:ℝ}(hx:x=0∨x=Real.pi){C:OrbitPlane→ℝ}
    (Ce:∀ y r,marginalLapseFactor S x (y,r)=marginalKappa S x+r^2*C (y,r))
    (t y v p:ℝ):
    marginalKappa S x*t*(v+t*(t*marginalGraphG S x C t y v p))=
      S.U (marginalGraphPoint S x y (t*v))*Real.exp (-S.a (marginalGraphPoint S x y (t*v)))*
        Real.sqrt (1+t^2*p^2) := by
  rw [marginalLapse_factor_literal S hx,Ce]
  unfold marginalGraphG
  let k:=marginalKappa S x
  let q:=Real.sqrt (1+t^2*p^2)
  have q0:0<1+q:=by dsimp [q];positivity
  have q2:q^2=1+t^2*p^2:=Real.sq_sqrt (by positivity)
  change k*t*(v+t*(t*(v*p^2/(1+q)+v^3*C (y,t*v)/k*q)))=
    t*v*(k+(t*v)^2*C (y,t*v))*q
  have k0:k≠0:=(marginalKappa_pos S x).ne'
  field_simp [k0,q0.ne']
  linear_combination -k*t*v*q2

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
