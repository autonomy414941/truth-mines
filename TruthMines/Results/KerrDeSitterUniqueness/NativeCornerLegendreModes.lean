/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.AxialODE
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedDriftModeZero
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarIntervalDerivative
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.Tactic

/-! # Actual Legendre projection on the angular half-strip

The native normalized Legendre polynomial profile at twice the
angular coordinate has the exact weighted eigenvalue. Its mean
against the sine weight vanishes for every positive index.
Classical integration by parts (in Wronskian form) and differentiation
under a compact angular integral give the actual homogeneous
mode equation from the smooth weighted corner equation.

All smoothness through the edges and the weighted equation are
explicit hypotheses. No assertion about weak limit regularity
or boundedness of actual limit modes is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity.Nodal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerLegendreProfile (j:ℕ)(θ:ℝ):ℝ:=axialLegendreProfile j (2*θ)

theorem cornerLegendreProfile_smooth (j:ℕ):ContDiff ℝ ∞ (cornerLegendreProfile j):=
  (axialLegendreProfile_smooth j).comp (contDiff_const.mul contDiff_id)

private def cornerLegendreWeight (θ:ℝ):ℝ:=Real.sin (2*θ)

private theorem cornerLegendreWeight_smooth:ContDiff ℝ ∞ cornerLegendreWeight:=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private theorem cornerLegendreWeight_deriv (θ:ℝ):HasDerivAt cornerLegendreWeight (2*Real.cos (2*θ)) θ:=by
  have H:HasDerivAt (fun θ:ℝ=>2*θ) 2 θ:=by simpa using (hasDerivAt_id θ).const_mul 2
  have D:=(Real.hasDerivAt_sin (2*θ)).comp θ H
  change HasDerivAt cornerLegendreWeight (Real.cos (2*θ)*2) θ at D
  convert D using 1
  ring

private theorem cornerLegendreWeight_edges:
    cornerLegendreWeight 0=0 ∧ cornerLegendreWeight (Real.pi/2)=0:=by
  constructor
  · simp [cornerLegendreWeight]
  · unfold cornerLegendreWeight
    rw [show 2*(Real.pi/2)=Real.pi by ring,Real.sin_pi]

theorem cornerLegendreProfile_weighted_equation (j:ℕ)(θ:ℝ):
    deriv (fun y=>Real.sin (2*y)*deriv (cornerLegendreProfile j) y) θ=
      -(4*(j:ℝ)*((j:ℝ)+1))*Real.sin (2*θ)*cornerLegendreProfile j θ:=by
  let f:=axialLegendreProfile j
  let q:=cornerLegendreProfile j
  have fs:ContDiff ℝ ∞ f:=axialLegendreProfile_smooth j
  have ds:ContDiff ℝ ∞ (deriv f):=(contDiff_infty_iff_deriv.mp fs).2
  have H(t:ℝ):HasDerivAt (fun θ:ℝ=>2*θ) 2 t:=by simpa using (hasDerivAt_id t).const_mul 2
  have qd:deriv q=fun t=>2*deriv f (2*t):=by
    funext t
    have D:=((fs.differentiable (by simp) (2*t)).hasDerivAt).comp t (H t)
    have J:=D.deriv
    change deriv q t=deriv f (2*t)*2 at J
    rw [J,mul_comm]
  have qdd:HasDerivAt (deriv q) (4*deriv (deriv f) (2*θ)) θ:=by
    rw [qd]
    have D:=(((ds.differentiable (by simp) (2*θ)).hasDerivAt).comp θ (H θ)).const_mul 2
    change HasDerivAt (fun t=>2*deriv f (2*t)) (2*(deriv (deriv f) (2*θ)*2)) θ at D
    convert D using 1
    ring
  change deriv (fun y=>cornerLegendreWeight y*deriv q y) θ=_
  have J:=((cornerLegendreWeight_deriv θ).mul qdd).deriv
  change deriv (fun y=>cornerLegendreWeight y*deriv q y) θ=
    2*Real.cos (2*θ)*deriv q θ+cornerLegendreWeight θ*(4*deriv (deriv f) (2*θ)) at J
  rw [J,qd]
  change (2*Real.cos (2*θ))*(2*deriv f (2*θ))+
    Real.sin (2*θ)*(4*deriv (deriv f) (2*θ))=
      -(4*(j:ℝ)*((j:ℝ)+1))*Real.sin (2*θ)*f (2*θ)
  linear_combination 4*axialLegendreProfile_equation j (2*θ)

theorem cornerLegendre_profile_weighted_mean_zero (j:ℕ)(hj:0<j):
    (∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*cornerLegendreProfile j θ)=0:=by
  let q:=cornerLegendreProfile j
  let w:=cornerLegendreWeight
  let lam:=4*(j:ℝ)*((j:ℝ)+1)
  have hl:0<lam:=by dsimp [lam];positivity
  have qs:ContDiff ℝ ∞ q:=cornerLegendreProfile_smooth j
  have qds:ContDiff ℝ ∞ (deriv q):=(contDiff_infty_iff_deriv.mp qs).2
  let F:=fun θ=>w θ*deriv q θ
  have Fs:ContDiff ℝ ∞ F:=cornerLegendreWeight_smooth.mul qds
  have hd(θ:ℝ):HasDerivAt F (-lam*(w θ*q θ)) θ:=by
    have H:deriv F θ= -lam*(w θ*q θ):=by
      have he:=cornerLegendreProfile_weighted_equation j θ
      change deriv F θ= -lam*w θ*q θ at he
      rw [he]
      ring
    rw [←H]
    exact (Fs.differentiable (by simp) θ).hasDerivAt
  have hI:Continuous (fun θ=>-lam*(w θ*q θ)):=
    continuous_const.mul (cornerLegendreWeight_smooth.continuous.mul qs.continuous)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>hd θ)
    (hI.intervalIntegrable 0 (Real.pi/2))
  rw [intervalIntegral.integral_const_mul] at E
  have hends:F (Real.pi/2)-F 0=0:=by simp [F,w,cornerLegendreWeight_edges.1,cornerLegendreWeight_edges.2]
  rw [hends] at E
  exact (mul_eq_zero.mp E).resolve_left (neg_ne_zero.mpr hl.ne')

theorem cornerLegendre_profile_weighted_mean_Icc_zero (j:ℕ)(hj:0<j):
    (∫θ in Icc (0:ℝ) (Real.pi/2),Real.sin (2*θ)*cornerLegendreProfile j θ)=0:=by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity)]
  exact cornerLegendre_profile_weighted_mean_zero j hj

/-- The exact doubled integration by parts, retaining the vanishing
weight at both edges instead of imposing boundary derivatives. -/
theorem cornerLegendre_weighted_pairing (j:ℕ){f:ℝ→ℝ}(fs:ContDiff ℝ ∞ f):
    (∫θ in (0:ℝ)..Real.pi/2,cornerLegendreProfile j θ*
      deriv (fun y=>Real.sin (2*y)*deriv f y) θ)=
    -(4*(j:ℝ)*((j:ℝ)+1))*(∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*cornerLegendreProfile j θ*f θ):=by
  let q:=cornerLegendreProfile j
  let w:=cornerLegendreWeight
  let lam:=4*(j:ℝ)*((j:ℝ)+1)
  let A:=fun θ=>w θ*deriv f θ
  let B:=fun θ=>w θ*deriv q θ
  let G:=fun θ=>q θ*A θ-f θ*B θ
  have qs:ContDiff ℝ ∞ q:=cornerLegendreProfile_smooth j
  have As:ContDiff ℝ ∞ A:=cornerLegendreWeight_smooth.mul (contDiff_infty_iff_deriv.mp fs).2
  have Bs:ContDiff ℝ ∞ B:=cornerLegendreWeight_smooth.mul (contDiff_infty_iff_deriv.mp qs).2
  have hd(θ:ℝ):HasDerivAt G (q θ*deriv A θ+lam*(w θ*q θ*f θ)) θ:=by
    have D:=(((qs.differentiable (by simp) θ).hasDerivAt).mul
      ((As.differentiable (by simp) θ).hasDerivAt)).sub
      (((fs.differentiable (by simp) θ).hasDerivAt).mul
        ((Bs.differentiable (by simp) θ).hasDerivAt))
    have hB:deriv B θ= -lam*w θ*q θ:=cornerLegendreProfile_weighted_equation j θ
    rw [hB] at D
    convert D using 1
    dsimp [A,B]
    ring
  have hI:IntervalIntegrable (fun θ=>q θ*deriv A θ) volume 0 (Real.pi/2):=
    (qs.continuous.mul (contDiff_infty_iff_deriv.mp As).2.continuous).intervalIntegrable _ _
  have hI':IntervalIntegrable (fun θ=>lam*(w θ*q θ*f θ)) volume 0 (Real.pi/2):=
    (continuous_const.mul ((cornerLegendreWeight_smooth.continuous.mul qs.continuous).mul fs.continuous)).intervalIntegrable _ _
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>hd θ) (hI.add hI')
  rw [intervalIntegral.integral_add hI hI',intervalIntegral.integral_const_mul] at E
  have hends:G (Real.pi/2)-G 0=0:=by simp [G,A,B,w,cornerLegendreWeight_edges.1,cornerLegendreWeight_edges.2]
  rw [hends] at E
  change (∫θ in (0:ℝ)..Real.pi/2,q θ*deriv A θ)= -lam*(∫θ in (0:ℝ)..Real.pi/2,w θ*q θ*f θ)
  linarith

/-- Actual angular coefficient, with the positive sine weight and
the normalized native Legendre basis. -/
def cornerLegendreMode (h:OrbitPlane→ℝ)(j:ℕ)(t:ℝ):ℝ:=
  ∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*cornerLegendreProfile j θ*h (t,θ)

theorem cornerLegendreMode_eq_integral_Icc (h:OrbitPlane→ℝ)(j:ℕ)(t:ℝ):
    cornerLegendreMode h j t=∫θ in Icc (0:ℝ) (Real.pi/2),Real.sin (2*θ)*cornerLegendreProfile j θ*h (t,θ):=by
  rw [cornerLegendreMode,intervalIntegral.integral_of_le (by positivity),integral_Icc_eq_integral_Ioc]

private theorem cornerLegendreMode_integrand_smooth (j:ℕ){h:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin (2*p.2)*cornerLegendreProfile j p.2*h p):=
  (((cornerLegendreWeight_smooth.mul (cornerLegendreProfile_smooth j)).comp contDiff_snd).mul hs)

theorem cornerLegendreMode_smooth (j:ℕ){h:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (cornerLegendreMode h j):=
  compactIntegral_contDiff_infty (by positivity) (cornerLegendreMode_integrand_smooth j hs)

/-- The two actual derivatives of the compact angular coefficient
are the angular coefficients of the corresponding time derivatives. -/
theorem cornerLegendreMode_two_derivatives (j:ℕ){h:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ h)(t:ℝ):
    deriv (cornerLegendreMode h j) t=cornerLegendreMode (orbD 0 h) j t ∧
    deriv (deriv (cornerLegendreMode h j)) t=cornerLegendreMode (orbD 0 (orbD 0 h)) j t:=by
  let F:=fun t θ=>Real.sin (2*θ)*cornerLegendreProfile j θ*h (t,θ)
  let G:=fun t θ=>Real.sin (2*θ)*cornerLegendreProfile j θ*orbD 0 h (t,θ)
  let H:=fun t θ=>Real.sin (2*θ)*cornerLegendreProfile j θ*orbD 0 (orbD 0 h) (t,θ)
  have Fcont:Continuous (fun p:OrbitPlane=>F p.1 p.2):=
    (cornerLegendreMode_integrand_smooth j hs).continuous
  have Gcont:Continuous (fun p:OrbitPlane=>G p.1 p.2):=
    (cornerLegendreMode_integrand_smooth j (orbD_smooth hs 0)).continuous
  have Hcont:Continuous (fun p:OrbitPlane=>H p.1 p.2):=
    (cornerLegendreMode_integrand_smooth j (orbD_smooth (orbD_smooth hs 0) 0)).continuous
  have dF(t θ:ℝ):HasDerivAt (fun y=>F y θ) (G t θ) t:=
    (sliceX_hasDeriv hs t θ).const_mul _
  have dG(t θ:ℝ):HasDerivAt (fun y=>G y θ) (H t θ) t:=
    (sliceX_hasDeriv (orbD_smooth hs 0) t θ).const_mul _
  have D1:=compactInterval_deriv (U:=univ) isOpen_univ (mem_univ t)
    (by positivity:0≤Real.pi/2) Fcont.continuousOn Gcont.continuousOn (fun y _ θ _=>dF y θ)
  have D2:=compactInterval_second_deriv (U:=univ) isOpen_univ (mem_univ t)
    (by positivity:0≤Real.pi/2) Fcont.continuousOn Gcont.continuousOn Hcont.continuousOn
    (fun y _ θ _=>dF y θ) (fun y _ θ _=>dG y θ)
  exact ⟨D1.deriv,D2.deriv⟩

/-- Project the actual weighted equation on the closed angular
strip. All smoothness at the two edges is a hypothesis. -/
theorem cornerLegendreMode_equation (j:ℕ)(hj:0<j){h:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ h)
    (a:ℝ→ℝ)
    (hEq:∀t θ,θ∈Icc (0:ℝ) (Real.pi/2)→
      Real.sin (2*θ)*(orbD 0 (orbD 0 h) (t,θ)+a t*orbD 0 h (t,θ))+
        orbD 1 (fun p=>Real.sin (2*p.2)*orbD 1 h p) (t,θ)=2*Real.sin (2*θ)):
    ∀t,deriv (deriv (cornerLegendreMode h j)) t+a t*deriv (cornerLegendreMode h j) t-
      4*(j:ℝ)*((j:ℝ)+1)*cornerLegendreMode h j t=0:=by
  intro t
  let q:=cornerLegendreProfile j
  let w:=cornerLegendreWeight
  let f:=fun y=>h (t,y)
  let A:=fun p:OrbitPlane=>w p.2*orbD 1 h p
  let F:=fun θ=>w θ*q θ*orbD 0 (orbD 0 h) (t,θ)
  let G:=fun θ=>w θ*q θ*orbD 0 h (t,θ)
  let B:=fun θ=>q θ*orbD 1 A (t,θ)
  let R:=fun θ=>w θ*q θ
  have qs:ContDiff ℝ ∞ q:=cornerLegendreProfile_smooth j
  have ws:=cornerLegendreWeight_smooth
  have fs:ContDiff ℝ ∞ f:=hs.comp (contDiff_const.prodMk contDiff_id)
  have As:ContDiff ℝ ∞ A:=(ws.comp contDiff_snd).mul (orbD_smooth hs 1)
  have e:deriv f=fun y=>orbD 1 h (t,y):=funext fun y=>(sliceY_hasDeriv hs t y).deriv
  have eb(θ:ℝ):B θ=q θ*deriv (fun y=>w y*deriv f y) θ:=by
    change q θ*orbD 1 A (t,θ)=_
    rw [e]
    exact congrArg (q θ*·) ((sliceY_hasDeriv As t θ).deriv).symm
  have hpair:(∫θ in (0:ℝ)..Real.pi/2,B θ)=
      -(4*(j:ℝ)*((j:ℝ)+1))*cornerLegendreMode h j t:=by
    rw [show B=fun θ=>q θ*deriv (fun y=>w y*deriv f y) θ from funext eb]
    exact cornerLegendre_weighted_pairing j fs
  have hFc:Continuous F:=((ws.mul qs).continuous.mul
    ((orbD_smooth (orbD_smooth hs 0) 0).continuous.comp (continuous_const.prodMk continuous_id)))
  have hGc:Continuous G:=((ws.mul qs).continuous.mul
    ((orbD_smooth hs 0).continuous.comp (continuous_const.prodMk continuous_id)))
  have hBc:Continuous B:=qs.continuous.mul
    ((orbD_smooth As 1).continuous.comp (continuous_const.prodMk continuous_id))
  have hFi:IntervalIntegrable F volume 0 (Real.pi/2):=hFc.intervalIntegrable 0 (Real.pi/2)
  have hGi:IntervalIntegrable (fun θ=>a t*G θ) volume 0 (Real.pi/2):=
    (continuous_const.mul hGc).intervalIntegrable _ _
  have hBi:IntervalIntegrable B volume 0 (Real.pi/2):=hBc.intervalIntegrable 0 (Real.pi/2)
  have E:(∫θ in (0:ℝ)..Real.pi/2,(F θ+a t*G θ)+B θ)=
      ∫θ in (0:ℝ)..Real.pi/2,2*R θ:=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ':θ∈Icc (0:ℝ) (Real.pi/2):=uIcc_of_le (by positivity:0≤Real.pi/2) ▸ hθ
    have H:=hEq t θ hθ'
    dsimp [F,G,B,R,w,A,cornerLegendreWeight]
    change Real.sin (2*θ)*q θ*orbD 0 (orbD 0 h) (t,θ)+
      a t*(Real.sin (2*θ)*q θ*orbD 0 h (t,θ))+
        q θ*orbD 1 (fun p=>Real.sin (2*p.2)*orbD 1 h p) (t,θ)=_
    linear_combination q θ*H
  rw [intervalIntegral.integral_add (hFi.add hGi) hBi,intervalIntegral.integral_add hFi hGi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hpair] at E
  have hzero:(∫θ in (0:ℝ)..Real.pi/2,R θ)=0:=cornerLegendre_profile_weighted_mean_zero j hj
  rw [hzero,mul_zero] at E
  obtain ⟨D1,D2⟩:=cornerLegendreMode_two_derivatives j hs t
  rw [D1,D2]
  change (∫θ in (0:ℝ)..Real.pi/2,F θ)+a t*(∫θ in (0:ℝ)..Real.pi/2,G θ)-
    4*(j:ℝ)*((j:ℝ)+1)*cornerLegendreMode h j t=0
  linarith only [E,show -(4*(j:ℝ)*((j:ℝ)+1))*cornerLegendreMode h j t=
    -4*(j:ℝ)*((j:ℝ)+1)*cornerLegendreMode h j t by ring]

/-- The smooth projected mode vanishes when its whole-line boundedness
is supplied, without asserting that bound from a weak limit. -/
theorem cornerLegendreMode_zero_of_bounded (j:ℕ)(hj:0<j){h:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ h)
    (a:ℝ→ℝ)(ha:∀t,|a t|≤2){M:ℝ}(hbound:∀t,|cornerLegendreMode h j t|≤M)
    (hEq:∀t θ,θ∈Icc (0:ℝ) (Real.pi/2)→
      Real.sin (2*θ)*(orbD 0 (orbD 0 h) (t,θ)+a t*orbD 0 h (t,θ))+
        orbD 1 (fun p=>Real.sin (2*p.2)*orbD 1 h p) (t,θ)=2*Real.sin (2*θ)):
    cornerLegendreMode h j=fun _=>0:=
  bounded_legendre_mode_zero j hj ((cornerLegendreMode_smooth j hs).of_le (by simp))
    hbound ha (cornerLegendreMode_equation j hj hs a hEq)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
