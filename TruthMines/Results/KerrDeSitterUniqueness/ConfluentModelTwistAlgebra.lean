/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKomar
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonReversalCharges
import all TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Tactic

/-! # Closed algebraic twist profile at the Kerr–Nariai confluence

The primitive is the actual oriented Komar primitive. In particular
the native horizon swap negates the charge and the potential.
The smooth fourth-order profile is obtained without dividing by the
vanishing axial sine at either pole.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

private theorem reflected_eq_of_interior {f g : OrbitPlane → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hrf : IsReflectedEven2D f)
    (hrg : IsReflectedEven2D g) (h : EqOn f g Exterior) (p : OrbitPlane) : f p = g p := by
  have hc : EqOn f g closedOrbitRect2 := by
    apply h.of_subset_closure hf.continuousOn hg.continuousOn
    · exact fun _ hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    · rw [show closure Exterior=closedOrbitRect2 by
        rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
        rfl]
  let F := fun q => f q - g q
  have hF : IsReflectedEven2D F := by
    intro x y
    dsimp [F]
    rw [(hrf x y).1,(hrf x y).2.1,(hrf x y).2.2.1,(hrf x y).2.2.2,
      (hrg x y).1,(hrg x y).2.1,(hrg x y).2.2.1,(hrg x y).2.2.2]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨x,hx,ex⟩ := reflected_fold (f:=fun x=>F (x,p.2))
    (fun x=>(hF x p.2).1) (fun x=>(hF x p.2).2.1) p.1
  obtain ⟨y,hy,ey⟩ := reflected_fold (f:=fun y=>F (x,y))
    (fun y=>(hF x y).2.2.1) (fun y=>(hF x y).2.2.2) p.2
  have he : F p=0 := by
    change F (p.1,p.2)=0
    rw [←ex,←ey]
    exact sub_eq_zero.mpr (hc ⟨hx,hy⟩)
  exact sub_eq_zero.mp he

private theorem primitive_profile {S : Space} (T : GlobalTwist S) (F : OrbitPlane→ℝ)
    (hF : ContDiff ℝ ∞ F) (hr : IsReflectedEven2D F)
    (h0 : ∀x, F (x,0) = -4*T.J)
    (hder : ∀x∈Ioo 0 π, ∀y, orbD 1 F (x,y)=twistY S (x,y)) :
    T.Y = F := by
  funext p
  apply reflected_eq_of_interior T.smooth.continuous hF.continuous T.reflected hr _ p
  intro z hz
  let f := fun y : ℝ => T.Y (z.1,y)-F (z.1,y)
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    have d := (sliceY_hasDeriv T.smooth z.1 y).sub (sliceY_hasDeriv hF z.1 y)
    rw [T.dy,hder z.1 hz.1 y,sub_self] at d
    exact d
  have eq := is_const_of_deriv_eq_zero (f:=f) (fun y =>(hd y).differentiableAt)
    (fun y =>(hd y).deriv) z.2 0
  have hz0 : f 0=0 := by simp [f,T.axisLeft,h0]
  rw [hz0] at eq
  exact sub_eq_zero.mp eq

namespace Kerr
variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P) (D : AngleClock P)

theorem twist_charge (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric P C D) q α β = P.Λ * modelMetric P C D q α β)
    (T : GlobalTwist (realized P C D hEin)) : T.J = P.komarAngularMomentum := by
  have hx : π/2 ∈ Ioo (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  exact (T.komar _ hx).symm.trans (komar P C D hEin hx)

theorem twist_closed_algebra (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric P C D) q α β = P.Λ * modelMetric P C D q α β)
    (T : GlobalTwist (realized P C D hEin)) :
    T.Y = fun p=> -2*T.J*komarPrimitive (r P C p) P.a (u P D p) := by
  let F := fun p=> -2*T.J*komarPrimitive (r P C p) P.a (u P D p)
  have hF : ContDiff ℝ ∞ F := by
    unfold F komarPrimitive
    have hs : ContDiff ℝ ∞ (r P C) := (Radial.r_smooth P C).comp contDiff_fst
    have hu := u_smooth P D
    have hn : ∀p : OrbitPlane, (r P C p)^2+P.a^2*(u P D p)^2 ≠ 0 :=
      fun p=>(sig_pos P C D p).ne'
    have H : ContDiff ℝ ∞ (fun p : OrbitPlane => (-2*T.J) *
      (u P D p*((3*(r P C p)^2+P.a^2)+(P.a^2-(r P C p)^2)*(u P D p)^2) /
        ((r P C p)^2+P.a^2*(u P D p)^2))) :=
      contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞
       (fun p : OrbitPlane => u P D p*((3*(r P C p)^2+P.a^2)+(P.a^2-(r P C p)^2)*(u P D p)^2))).div
       (by fun_prop) hn)
    exact H
  apply primitive_profile T F hF
  · intro x y
    simp [F,r,u,Radial.r_reflect_zero,Radial.r_reflect_pi,
      Polar.u_reflect_zero,Polar.u_reflect_pi]
  · intro x
    simp [F,r,u,Polar.u_zero,primitive_one (Radial.r_pos P C x)]
    ring
  · intro x hx y
    have h := integrand_eq P C D x y hx
    have d := sliceY_hasDeriv hF x y
    have hf : (fun t=>F (x,t)) =
        fun t=> -2*T.J*komarPrimitive (Radial.r P C x) P.a (Polar.u D t) := rfl
    rw [hf] at d
    have hs : DifferentiableAt ℝ (fun t=>komarPrimitive (Radial.r P C x) P.a (Polar.u D t)) y :=
      ((primitive_derivative (b:=P.a) (z:=Polar.u D y) (Radial.r_pos P C x)).comp y (Polar.u_rate D y)).differentiableAt
    have dd := d.unique (hs.hasDerivAt.const_mul (-2*T.J))
    rw [dd,twistY_eq _ (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
    have hJ := twist_charge P C D hEin T
    unfold SubextremalKerrDeSitterParams.komarAngularMomentum at hJ
    change _ = -((μ P C D)⁻¹ * ((sin y*v₀ P C D (x,y))^3/(sin x*u₀ P C D (x,y)))) *
      pderivOrbitX (drag P C D) (x,y)
    have hJ' : T.J=P.M*P.a/(xi P)^2 := hJ
    rw [hJ']
    calc
      _ = -((2*P.M*P.a/(xi P)^2)*deriv (fun t=>komarPrimitive (Radial.r P C x) P.a (Polar.u D t)) y) := by ring
      _ = _ := by rw [←h]; ring
end Kerr

namespace Nariai
variable (Q : KerrNariaiParams) (C : AngleClock Q)

theorem twist_charge (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric Q C) q α β = Q.Λ * modelMetric Q C q α β)
    (T : GlobalTwist (realized Q C hEin)) : T.J = Q.komarAngularMomentum := by
  have hx : π/2 ∈ Ioo (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  exact (T.komar _ hx).symm.trans (komar Q C hEin hx)

theorem komarCoeff_charge : komarCoeff Q = 2*Q.komarAngularMomentum*(3+spinSq Q) := by
  unfold komarCoeff radiusSq KerrNariaiParams.komarAngularMomentum
  rw [xi_eq]
  have h1 : (3+spinSq Q)≠0 := by unfold spinSq; positivity
  have h2 : (1+spinSq Q)≠0 := by unfold spinSq; positivity
  have h3 : (3-spinSq Q)≠0 := by linarith [spinSq_lt_one Q]
  change _ = 2*(3*Q.s_p*(1-spinSq Q)/(Q.Λ*(3-spinSq Q)^2))*(3+spinSq Q)
  field_simp [h1,h2,h3,Q.Λ_pos.ne']

theorem twist_closed_algebra (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric Q C) q α β = Q.Λ * modelMetric Q C q α β)
    (T : GlobalTwist (realized Q C hEin)) :
    T.Y = fun p=> -(komarCoeff Q)*komarPrimitive Q (Polar.u C p.2) := by
  let F := fun p:OrbitPlane=> -(komarCoeff Q)*komarPrimitive Q (Polar.u C p.2)
  have hF : ContDiff ℝ ∞ F := by
    unfold F komarPrimitive
    have hu : ContDiff ℝ ∞ (fun p : OrbitPlane => Polar.u C p.2) :=
      (Polar.u_smooth C (polConst_pos Q).le).comp contDiff_snd
    have H : ContDiff ℝ ∞ (fun p : OrbitPlane => -(komarCoeff Q) *
      (Polar.u C p.2 * (1-polConst Q*(Polar.u C p.2)^2) /
        (1+spinSq Q*(Polar.u C p.2)^2))) :=
      contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞
        (fun p : OrbitPlane => Polar.u C p.2 * (1-polConst Q*(Polar.u C p.2)^2))).div
      (by fun_prop) (fun p=>by unfold spinSq; positivity))
    exact H
  apply primitive_profile T F hF
  · intro x y
    simp [F,Polar.u_reflect_zero,Polar.u_reflect_pi]
  · intro x
    rw [show F (x,0) = -(komarCoeff Q)*komarPrimitive Q 1 by simp [F,Polar.u_zero],
      primitive_one,komarCoeff_charge,twist_charge Q C hEin T]
    have he : (3+spinSq Q)≠0 := by unfold spinSq; positivity
    field_simp [he]
    ring
  · intro x hx y
    have h := integrand_eq Q C x y hx
    have d := sliceY_hasDeriv hF x y
    have hs : DifferentiableAt ℝ (fun t=>komarPrimitive Q (Polar.u C t)) y :=
      ((primitive_derivative Q (Polar.u C y)).comp y (Polar.u_rate C y)).differentiableAt
    have dd := d.unique (hs.hasDerivAt.const_mul (-(komarCoeff Q)))
    rw [dd,twistY_eq _ (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
    change _ = -((μ Q C)⁻¹ * ((sin y*v₀ Q C (x,y))^3/(sin x*u₀ Q C (x,y)))) *
      pderivOrbitX (drag Q) (x,y)
    calc
      _ = -(komarCoeff Q*deriv (fun t=>komarPrimitive Q (Polar.u C t)) y) := by ring
      _ = _ := by rw [←h]; ring

theorem primitive_confluent (z : ℝ) :
    (3+spinSq Q)*komarPrimitive Q z =
      Kerr.komarPrimitive (sqrt (radiusSq Q)) (Q.s_p*sqrt (radiusSq Q)) z := by
  have hs := sq_sqrt (radiusSq_pos Q).le
  have h1 : (3+spinSq Q)≠0 := by unfold spinSq; positivity
  have h2 : (1+spinSq Q*z^2)≠0 := by unfold spinSq; positivity
  have hr := (radiusSq_pos Q).ne'
  unfold komarPrimitive polConst Kerr.komarPrimitive
  rw [mul_pow,hs]
  rw [show radiusSq Q + Q.s_p^2*radiusSq Q*z^2 = radiusSq Q*(1+spinSq Q*z^2) by ring]
  field_simp [h1,h2,hr]
  ring

theorem twist_common_algebra (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric Q C) q α β = Q.Λ * modelMetric Q C q α β)
    (T : GlobalTwist (realized Q C hEin)) :
    T.Y = fun p=> -2*T.J*Kerr.komarPrimitive (sqrt (radiusSq Q))
      (Q.s_p*sqrt (radiusSq Q)) (Polar.u C p.2) := by
  funext p
  rw [twist_closed_algebra Q C hEin T,komarCoeff_charge,twist_charge Q C hEin T,
    ←primitive_confluent]
  ring
end Nariai

/-- The actual plain horizon reflection reverses the oriented charge. -/
theorem swap_twist_charge (S : Space) (T : GlobalTwist S)
    (R : GlobalTwist (HorizonReversal.swap S)) : R.J = -T.J := by
  have hx : π/2 ∈ Ioo (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  have hy : π-π/2 ∈ Ioo (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [←R.komar _ hx,HorizonReversal.swapped_komar,T.komar _ hy]

theorem swap_twist_algebra (S : Space) (T : GlobalTwist S)
    (R : GlobalTwist (HorizonReversal.swap S)) :
    R.Y = fun p => -T.Y (HorizonReversal.orbitRev p) := by
  let F := fun p=> -T.Y (HorizonReversal.orbitRev p)
  have hF : ContDiff ℝ ∞ F := (T.smooth.comp HorizonReversal.orbitRev_smooth).neg
  apply primitive_profile R F hF
  · intro x y
    have h := HorizonReversal.even_comp T.reflected x y
    exact ⟨congrArg Neg.neg h.1,congrArg Neg.neg h.2.1,
      congrArg Neg.neg h.2.2.1,congrArg Neg.neg h.2.2.2⟩
  · intro x
    simp [F,HorizonReversal.orbitRev,T.axisLeft,swap_twist_charge S T R]
  · intro x hx y
    have hp : π-x∈Ioo (0:ℝ) π := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have dx := sliceY_hasDeriv hF x y
    have d := (sliceY_hasDeriv T.smooth (π-x) y).neg
    have eq := dx.unique (show HasDerivAt (fun t=>F (x,t)) _ y from d)
    rw [eq,T.dy,twistY_eq S (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne',
      twistY_eq _ (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
    unfold weight
    rw [HorizonReversal.swapped_U,HorizonReversal.swapped_V]
    change -(-(S.μ⁻¹*(S.V (π-x,y)^3/S.U (π-x,y)))*pderivOrbitX S.drag (π-x,y)) = -(S.μ⁻¹*(S.V (π-x,y)^3/S.U (π-x,y)))*
      pderivOrbitX (S.drag∘HorizonReversal.orbitRev) (x,y)
    rw [HorizonReversal.orbit_derivative_rev S.drag_smooth]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
