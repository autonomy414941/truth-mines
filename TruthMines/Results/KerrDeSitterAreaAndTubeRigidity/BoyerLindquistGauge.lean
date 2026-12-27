module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricSigns
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CoulombChart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The real principal-frame boost of the exact Kerr–de Sitter solution

We use the oriented isothermal derivatives
`2∂ = √Δ ∂ᵣ + i √((1-u²)Δᵤ) ∂ᵤ`. Writing the boost as the logarithm of
a quotient keeps it real and avoids making any choice of a complex Weyl
eigenframe. All derivatives below are derivatives of the actual lapse, twist
and boost, not jet variables stipulated to have particular values.
-/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist
open Radial

def Ypol (a r u : ℝ) := -3*(sig a r u)^2-a^2*(1-5*u^2)*sig a r u+2*a^4*u^2*(1-u^2)

private theorem xi_ne {l a : ℝ} (hl : 0≤l) : kdsXi (3*l) a ≠ 0 :=
  (kdsXi_pos (by positivity : 0≤3*l) _).ne'

theorem dRad {l M a r : ℝ} : HasDerivAt (delta l M a) (Radial.slope l M a r) r := by
  have da : HasDerivAt (fun t : ℝ => t^2+a^2) (2*r) r := by
    simpa using ((hasDerivAt_id r).pow 2).add_const (a^2)
  have db : HasDerivAt (fun t : ℝ => 1-l*t^2) (-(l*(2*r))) r := by
    simpa using (((hasDerivAt_id r).pow 2).const_mul l).const_sub 1
  have dc : HasDerivAt (fun t : ℝ => 2*M*t) (2*M) r := by
    simpa using (hasDerivAt_id r).const_mul (2*M)
  exact ((da.mul db).sub dc).congr_deriv (by dsimp [Radial.slope]; ring)

theorem sigma_r (a r u : ℝ) :
    HasDerivAt (fun t => sig a t u) (2*r) r := by
  simpa [sig,kdsSigma] using ((hasDerivAt_id r).pow 2).add_const (a^2*u^2)

theorem sigma_u (a r u : ℝ) :
    HasDerivAt (fun t => sig a r t) (2*a^2*u) u := by
  convert (((hasDerivAt_id u).pow 2).const_mul (a^2)).const_add (r^2) using 1 <;>
    simp [sig,kdsSigma]; ring

theorem polar_b (u : ℝ) : HasDerivAt (fun t : ℝ => 1-t^2) (-2*u) u := by
  simpa using (((hasDerivAt_id u).pow 2).const_sub 1)

/-- The axial numerator is exactly the difference of two squares used for
the principal boost; its exterior positivity gives its real smooth branch. -/
theorem factors {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    G l M a r u = P l a r u ^ 2 - E l M a r u ^ 2 ∧
    0 < P l a r u-E l M a r u ∧ 0 < P l a r u+E l M a r u := by
  have d := Real.sq_sqrt hd.le
  have b := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have q : 0 < 1+l*a^2*u^2 := by positivity
  have f := Real.sq_sqrt q.le
  have pp : 0 < P l a r u := by unfold P w; positivity
  have gp := kdsMetricA_pos (a:=a) (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu
  change 0 < G l M a r u at gp
  have eq : G l M a r u = P l a r u ^ 2 - E l M a r u ^ 2 := by
    unfold G P E w v dr
    unfold kdsMetricA kdsDeltaU kdsPolarB kdsDeltaR
    simp only [mul_pow,d,b,f]
    unfold delta
    ring
  refine ⟨eq,?_,?_⟩
  all_goals
    have e : |E l M a r u| < |P l a r u| := sq_lt_sq.mp (by linarith)
    rw [abs_of_pos pp] at e
    rcases abs_lt.mp e with ⟨el,er⟩
    linarith

/-- True coordinate derivatives of the twist, divided by the axial norm:
the apparently singular extra polar factor cancels identically. -/
theorem twist_over_axial {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) :
    deriv (fun t => twist l M a t u) r/axial l M a r u =
      4*M*a^3*u*(1-u^2)*r/(sig a r u*G l M a r u) ∧
    deriv (fun t => twist l M a r t) u/axial l M a r u =
      2*M*a*Ypol a r u/(sig a r u*G l M a r u) := by
  have xi := xi_ne (a:=a) hl
  have sn : sig a r u ≠ 0 := (kdsSigma_pos (a:=a) (p:=(r,u)) hr).ne'
  have gn : G l M a r u ≠ 0 := (kdsMetricA_pos (a:=a) (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu).ne'
  have bn : 1-u^2≠0 := (sub_pos.mpr hu).ne'
  let K := (kdsXi (3*l) a)^2
  have kn : K≠0 := pow_ne_zero 2 xi
  have den : K*sig a r u≠0 := mul_ne_zero kn sn
  have fR := (((sigma_r a r u).const_mul (2*M*a*(u^3-3*u))).sub_const
    (2*M*a^3*u*(1-u^2)^2)).div ((sigma_r a r u).const_mul K) den
  have fU := ((((((hasDerivAt_id u).pow 3).sub ((hasDerivAt_id u).const_mul 3)).const_mul (2*M*a)).mul
    (sigma_u a r u)).sub (((hasDerivAt_id u).const_mul (2*M*a^3)).mul ((polar_b u).pow 2))).div
    ((sigma_u a r u).const_mul K) den
  have ax : axial l M a r u = (1-u^2)*G l M a r u/(K*sig a r u) := rfl
  constructor
  · rw [show deriv (fun t => twist l M a t u) r = _ from fR.deriv,ax]
    field_simp [kn,sn,gn,bn]; ring
  · rw [show deriv (fun t => twist l M a r t) u = _ from fU.deriv,ax]
    unfold Ypol
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,id_eq]
    field_simp [kn,sn,gn,bn]; ring

/-- The real component after canceling the common exterior factors. -/
theorem radial_boost_twist_identity (l M a r u : ℝ) :
    sig a r u*(2*r*delta l M a r-(r^2+a^2)*Radial.slope l M a r/2)
       - M*Ypol a r u = r*G l M a r u := by
  unfold Ypol sig kdsSigma G kdsMetricA kdsPolarB kdsDeltaR kdsDeltaU delta Radial.slope
  ring

private theorem real_boost_derivative {P₀ E₀ : ℝ→ℝ} {p e s : ℝ}
    (dP : HasDerivAt P₀ p s) (dE : HasDerivAt E₀ e s)
    (hm : 0<P₀ s-E₀ s) (hp : 0<P₀ s+E₀ s) :
    HasDerivAt (fun y => Real.log ((P₀ y-E₀ y)/(P₀ y+E₀ y)))
      (2*(E₀ s*p-P₀ s*e)/(P₀ s^2-E₀ s^2)) s := by
  convert (((dP.sub dE).div (dP.add dE) hp.ne').log (div_ne_zero hm.ne' hp.ne')) using 1
  simp only [Pi.sub_apply,Pi.add_apply,Pi.div_apply]
  rw [sq_sub_sq]
  field_simp [hm.ne',hp.ne']
  ring

/-- Scaled derivatives of the real principal boost. These remain valid at
zero rotation without dividing by the twist or the Weyl eigenvalue. -/
theorem boost_scaled {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    dr l M a r/2 * deriv (fun s => boost l M a s u) r =
      a*v u*w l a u*(2*r*delta l M a r-(r^2+a^2)*Radial.slope l M a r/2)/G l M a r u ∧
    v u*w l a u/2 * deriv (fun s => boost l M a r s) u =
      a*u*dr l M a r*(r^2+a^2)*(1+l*a^2)/G l M a r u := by
  obtain ⟨fac,minus,plus⟩ := factors hl hM hr hu hd
  have dv : 0<v u := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have dw : 0<w l a u := by unfold w; positivity
  have dd : 0<dr l M a r := Real.sqrt_pos.mpr hd
  have gn : G l M a r u ≠ 0 := (kdsMetricA_pos (a:=a) (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu).ne'
  have vv : (v u)^2=1-u^2 := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have ww : (w l a u)^2=1+l*a^2*u^2 := Real.sq_sqrt (by positivity)
  have kk : (dr l M a r)^2=delta l M a r := Real.sq_sqrt hd.le
  have hPr : HasDerivAt (fun s => P l a s u) ((2*r)*w l a u) r := by
    simpa [P] using ((((hasDerivAt_id r).pow 2).add_const (a^2)).mul_const (w l a u))
  have hEr : HasDerivAt (fun s => E l M a s u)
      ((a*v u)*(Radial.slope l M a r/(2*dr l M a r))) r :=
    ((dRad (l:=l) (M:=M) (a:=a) (r:=r)).sqrt hd.ne').const_mul (a*v u)
  have hPu : HasDerivAt (fun s => P l a r s) ((r^2+a^2)*(l*a^2*(2*u)/(2*w l a u))) u := by
    have q := ((((hasDerivAt_id u).pow 2).const_mul (l*a^2)).const_add 1).sqrt
      (by positivity : 1+l*a^2*u^2 ≠ 0)
    simpa [P,w] using q.const_mul (r^2+a^2)
  have hEu : HasDerivAt (fun s => E l M a r s)
      ((a*((-2*u)/(2*v u)))*dr l M a r) u :=
    (((polar_b u).sqrt (sub_pos.mpr hu).ne').const_mul a).mul_const _
  constructor
  · have hq := real_boost_derivative hPr hEr minus plus
    change dr l M a r/2 * deriv _ r=_
    rw [show deriv (fun s => boost l M a s u) r = _ from hq.deriv,← fac]
    unfold E P
    field_simp [gn,dd.ne']
    linear_combination 4*a*r*kk
  · have hq := real_boost_derivative hPu hEu minus plus
    rw [show deriv (fun s => boost l M a r s) u = _ from hq.deriv,← fac]
    unfold E P
    field_simp [gn,dv.ne',dw.ne']
    linear_combination a*u*(ww+l*a^2*vv)

theorem coulombConnection_eq {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    coulombConnection l M a r u =
      ⟨a*r*(v u*w l a u)/sig a r u, a*u*dr l M a r/sig a r u⟩ := by
  have ⟨br,bu⟩ := boost_scaled hl hM hr hu hd
  have ⟨yr,yu⟩ := twist_over_axial (a:=a) hl hM hr hu
  have sn : sig a r u ≠ 0 := (kdsSigma_pos (a:=a) (p:=(r,u)) hr).ne'
  have gn : G l M a r u ≠ 0 := (kdsMetricA_pos (a:=a) (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu).ne'
  have e := radial_boost_twist_identity l M a r u
  have f : G l M a r u = sig a r u*(r^2+a^2)*(1+l*a^2)+2*M*r*a^2*(1-u^2) := by
    unfold G
    rw [kdsMetricA_eq_pos_form]
    unfold kdsXi kdsPolarB sig
    ring
  apply Complex.ext
  · change _ - _ = _
    rw [br,yu]
    field_simp [sn,gn]
    linear_combination 2*a*v u*w l a u*e
  · change _ + _ = _
    rw [bu,yr]
    field_simp [sn,gn]
    linear_combination -2*a*u*dr l M a r*f

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
