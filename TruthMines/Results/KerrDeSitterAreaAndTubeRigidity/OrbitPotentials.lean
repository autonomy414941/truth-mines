module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquistGauge
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The principal boost, area radius and gauged twist of the exact metric -/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist Radial

theorem shape_eq {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    shape l M a r u = Real.log (axial l M a r u / rho l M a r u) := by
  have vx : 0<v u := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have wx : 0<w l a u := by unfold w; positivity
  have kk : 0<dr l M a r := Real.sqrt_pos.mpr hd
  have xx := kdsXi_pos (by positivity : 0≤3*l) a
  have ss : 0<sig a r u := kdsSigma_pos (p:=(r,u)) hr
  have gg : 0<G l M a r u := kdsMetricA_pos (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu
  have ax : axial l M a r u=(1-u^2)*G l M a r u/(kdsXi (3*l) a^2*sig a r u) := rfl
  rw [ax]
  unfold rho shape
  simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_pow]
  ring

def radialF (l M a r u : ℝ) :=
  4*r*(r^2+a^2)*(1+l*a^2*u^2)-a^2*(1-u^2)*Radial.slope l M a r

def angularF (l M a r u : ℝ) :=
  2*l*a^2*u*(r^2+a^2)^2+2*a^2*u*delta l M a r

private theorem metric_eq (l M a r u : ℝ) : G l M a r u =
    (r^2+a^2)^2*(1+l*a^2*u^2)-a^2*(1-u^2)*delta l M a r := by
  unfold G kdsMetricA kdsDeltaU kdsPolarB kdsDeltaR delta
  ring

private theorem metric_r (l M a r u : ℝ) :
    HasDerivAt (fun s => G l M a s u) (radialF l M a r u) r := by
  simp_rw [metric_eq]
  exact ((((((hasDerivAt_id r).pow 2).add_const (a^2)).pow 2).mul_const (1+l*a^2*u^2)).sub
    ((dRad (l:=l) (M:=M) (a:=a) (r:=r)).const_mul (a^2*(1-u^2)))).congr_deriv
      (by dsimp [radialF]; ring)

private theorem metric_u (l M a r u : ℝ) :
    HasDerivAt (fun s => G l M a r s) (angularF l M a r u) u := by
  simp_rw [metric_eq]
  exact ((((((hasDerivAt_id u).pow 2).const_mul (l*a^2)).const_add 1).const_mul ((r^2+a^2)^2)).sub
    (((polar_b u).const_mul (a^2)).mul_const (delta l M a r))).congr_deriv
      (by dsimp [angularF]; ring)

/-- Derivatives computed from the actual axial norm and determinant of the
Killing block. They are only evaluated in the open orbit rectangle. -/
theorem scaled_shape {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    dr l M a r/2*deriv (fun s => shape l M a s u) r =
      dr l M a r*radialF l M a r u/(2*G l M a r u)-r*dr l M a r/sig a r u-
        Radial.slope l M a r/(4*dr l M a r) ∧
    v u*w l a u/2*deriv (fun s => shape l M a r s) u =
      -(w l a u)*u/(2*v u)+v u*w l a u*angularF l M a r u/(2*G l M a r u)-
        a^2*u*(v u*w l a u)/sig a r u-l*a^2*u*v u/(2*w l a u) := by
  have vx : 0<v u := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have wx : 0<w l a u := by unfold w; positivity
  have kk : 0<dr l M a r := Real.sqrt_pos.mpr hd
  have ss : 0<sig a r u := kdsSigma_pos (p:=(r,u)) hr
  have gg : 0<G l M a r u := kdsMetricA_pos (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu
  have dK := ((dRad (l:=l) (M:=M) (a:=a) (r:=r)).sqrt hd.ne').log kk.ne'
  have dV := ((polar_b u).sqrt (sub_pos.mpr hu).ne').log vx.ne'
  have hW := ((((hasDerivAt_id u).pow 2).const_mul (l*a^2)).const_add 1).sqrt
    (by positivity : 1+l*a^2*u^2 ≠ 0)
  have dW : HasDerivAt (fun t => Real.log (w l a t)) ((l*a^2*(2*u)/(2*w l a u))/w l a u) u :=
    (hW.log wx.ne').congr_deriv (by dsimp [w]; ring)
  have pr₁ := ((metric_r l M a r u).log gg.ne').const_add (Real.log (1-u^2))
  have pr₂ := (pr₁.sub ((sigma_r a r u).log ss.ne')).sub dK
  have pr := ((pr₂.sub_const (Real.log (v u))).sub_const (Real.log (w l a u))).sub_const
    (Real.log (kdsXi (3*l) a))
  have pu₁ := ((polar_b u).log (sub_pos.mpr hu).ne').add ((metric_u l M a r u).log gg.ne')
  have pu₂ := (pu₁.sub ((sigma_u a r u).log ss.ne')).sub_const (Real.log (dr l M a r))
  have pu := ((pu₂.sub dV).sub dW).sub_const (Real.log (kdsXi (3*l) a))
  constructor
  · rw [show deriv (fun s => shape l M a s u) r = _ from pr.deriv]
    change dr l M a r/2 * ((radialF l M a r u/G l M a r u-2*r/sig a r u)-
       Radial.slope l M a r/(2*dr l M a r)/dr l M a r)=_
    field_simp [kk.ne',ss.ne',gg.ne']; ring
  · rw [show deriv (fun s => shape l M a r s) u = _ from pu.deriv]
    change v u*w l a u/2 * ((((-2*u/(1-u^2)+angularF l M a r u/G l M a r u)-
        2*a^2*u/sig a r u)-(-2*u/(2*v u))/v u)-(l*a^2*(2*u)/(2*w l a u))/w l a u)=_
    rw [← (show (v u)^2=1-u^2 from Real.sq_sqrt (sub_nonneg.mpr hu.le))]
    field_simp [vx.ne',wx.ne',ss.ne',gg.ne']; ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
