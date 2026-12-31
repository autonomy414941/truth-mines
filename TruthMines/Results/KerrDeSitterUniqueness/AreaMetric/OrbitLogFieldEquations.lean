module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrthonormalOrbitRules
import Mathlib.Tactic

/-! # Exact scalar equations for the full physical density and ratio gradients. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ×ℝ)

def orbitLogDensity (F:Fields)(p:Plane):ℝ:=Real.log (F.lapse p)+Real.log (F.axial p)
def orbitDensityDrift (F:Fields)(p:Plane):ℝ:=3*orbitLogDensity F p
def orbitSpinSq (μ:ℝ)(F:Fields)(p:Plane):ℝ:=scale F.conformal p*rotationSq μ F p
def orbitTwistWeight (F:Fields)(p:Plane):ℝ:=expWeight (-4) (logRadius F) p

theorem logLapse_drift {μ Λ:ℝ}{F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω):
    drift μ (orbitRadius F) (fun z=>Real.log (F.lapse z)) p=
      -Λ*Real.exp (2*F.conformal p)+rotationSq μ F p/2:=by
  obtain ⟨u,v⟩:=S.positive _ hp
  have U:=S.Ureg.contDiffAt (O.mem_nhds hp)
  have V:=S.Vreg.contDiffAt (O.mem_nhds hp)
  have E:=S.equationU p hp
  unfold conformalEqU at E
  have G:∀ᶠ z in 𝓝 (F.lapse p),HasDerivAt Real.log z⁻¹ z:=by
    filter_upwards [eventually_ne_nhds u.ne'] with z hz
    exact Real.hasDerivAt_log hz
  rw [drift_chain μ (orbitRadius F) (φ':=fun z:ℝ=>z⁻¹) U G (hasDerivAt_inv u.ne')]
  unfold drift orbitRadius rotationSq
  rw [dot_mul_left μ (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num))]
  rw [dot_comm μ F.axial F.lapse]
  field_simp [u.ne',v.ne'] at E ⊢
  linear_combination F.lapse p * E

theorem density_lap_eq_drift {μ:ℝ}{F:Fields}{p:Plane}
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)
    (u:0<F.lapse p)(v:0<F.axial p)(f:Plane→ℝ):
    lap μ F.conformal (orbitLogDensity F) f p=scale F.conformal p*drift μ (orbitRadius F) f p:=by
  have D:DifferentiableAt ℝ (orbitRadius F) p:=U.mul V
  have E:orbitLogDensity F=ᶠ[𝓝 p] fun z=>Real.log (orbitRadius F z):=by
    filter_upwards [U.continuousAt.tendsto.eventually (lt_mem_nhds u),V.continuousAt.tendsto.eventually (lt_mem_nhds v)] with z uz vz
    exact (Real.log_mul uz.ne' vz.ne').symm
  have Z:=dot_chain_right μ f D (Real.hasDerivAt_log (mul_ne_zero u.ne' v.ne'))
  have eq:conformalDot μ (orbitLogDensity F) f p=conformalDot μ (orbitRadius F) f p/(orbitRadius F p):=by
    rw [dot_comm μ (orbitLogDensity F) f]
    unfold conformalDot dxConformal dyConformal at *
    rw [directional_congr _ E,directional_congr _ E,Z]
    have H:=dot_comm μ (orbitRadius F) f p
    unfold conformalDot dxConformal dyConformal at H
    rw [←H]
    ring
  unfold lap drift
  rw [eq]

theorem density_lap_three {μ:ℝ}{F:Fields}{p:Plane}
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)
    (u:0<F.lapse p)(v:0<F.axial p)(f:Plane→ℝ):
    lap μ F.conformal (orbitDensityDrift F) f p=
      scale F.conformal p*drift μ (orbitRadius F) f p+2*orthoPair μ F.conformal (orbitLogDensity F) f p:=by
  have D:DifferentiableAt ℝ (orbitLogDensity F) p:=(U.log u.ne').add (V.log v.ne')
  have eq(i:OrbitSlot):orbitD i (orbitDensityDrift F) p=3*orbitD i (orbitLogDensity F) p:=by
    have H:=orbitD_linear 3 D (differentiableAt_const (0:ℝ)) i
    change _=3*orbitD i (orbitLogDensity F) p+directional (planarBasis i) (fun _=>0) p at H
    rw [directional_const,add_zero] at H
    have E:orbitDensityDrift F=(fun z=>3*orbitLogDensity F z+0):=by funext z;unfold orbitDensityDrift;ring
    rw [E];exact H
  rw [←density_lap_eq_drift U V u v f]
  unfold lap orthoPair
  simp only [dot_forms,dot,d,eq]
  ring

theorem native_density_three_fields {μ Λ:ℝ}{F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω):
    let a:=F.conformal
    let t:=orbitLogDensity F
    let s:=orbitLogRatio F
    let l:=orbitDensityDrift F
    lap μ a l t p = -2*Λ+2*gradSq μ a t p ∧
    lap μ a l s p = -orbitSpinSq μ F p+2*orthoPair μ a t s p∧
    lap μ a l F.twist p=4*orthoPair μ a t F.twist p+2*orthoPair μ a s F.twist p∧
    lap μ a l (logRadius F) p= -Λ-orbitSpinSq μ F p/2+2*orthoPair μ a t (logRadius F) p:=by
  obtain ⟨u,v⟩:=S.positive _ hp
  let U:=fun z=>Real.log (F.lapse z)
  let V:=logRadius F
  let a:=F.conformal
  let t:=orbitLogDensity F
  let s:=orbitLogRatio F
  have ur:=S.Ureg.contDiffAt (O.mem_nhds hp)
  have vr:=S.Vreg.contDiffAt (O.mem_nhds hp)
  have ud:=ur.differentiableAt (by norm_num);have vd:=vr.differentiableAt (by norm_num)
  have u2:ContDiffAt ℝ 2 U p:=ur.log u.ne'
  have v2:ContDiffAt ℝ 2 V p:=vr.log v.ne'
  have E:=logLapse_drift O S hp
  have B:=logRadius_drift O S hp
  have D:=twist_drift O S hp
  have Et:drift μ (orbitRadius F) t p= -2*Λ*Real.exp (2*a p):=by
    have X:=drift_linear μ 1 (orbitRadius F) u2 v2
    simp only [one_mul] at X
    change drift μ (orbitRadius F) t p=_ at X
    rw [X,E,B,rotationSq];ring
  have Es:drift μ (orbitRadius F) s p= -rotationSq μ F p:=by
    have X:=drift_linear μ (-1) (orbitRadius F) u2 v2
    have H:(fun z=> -1*U z+V z)=s:=by funext z;unfold U V s orbitLogRatio;ring
    rw [H,E,B,rotationSq] at X
    rw [X];unfold rotationSq;ring
  have wv:∀z:Plane,V z=(t z+s z)/2:=by
    intro z;unfold V t s orbitLogRatio orbitLogDensity;ring
  have dt:ContDiffAt ℝ 2 t p:=u2.add v2
  have ds:ContDiffAt ℝ 2 s p:=v2.sub u2
  have dV(i:OrbitSlot):orbitD i V p=(orbitD i t p+orbitD i s p)/2:=by
    have H:=orbitD_linear (1/2:ℝ) (dt.differentiableAt (by norm_num))
      ((ds.differentiableAt (by norm_num)).const_mul (1/2:ℝ)) i
    have K:(fun z=>(1/2:ℝ)*t z+(1/2:ℝ)*s z)=V:=by
      funext z;rw [wv z];ring
    rw [K] at H
    have Q:=dir_chain (v:=planarBasis i) (ds.differentiableAt (by norm_num))
      ((hasDerivAt_id (s p)).const_mul (1/2:ℝ))
    have E:orbitD i (fun z=>(1/2:ℝ)*s z) p=(1/2)*orbitD i s p:=by
      simpa only [orbitD,directional,id_eq,mul_one] using Q
    rw [H,E];ring
  have Y:orthoPair μ a V F.twist p=(orthoPair μ a t F.twist p+orthoPair μ a s F.twist p)/2:=by
    unfold orthoPair
    simp only [dot_forms,dot,d,dV];ring
  have Z:scale a p*Real.exp (2*a p)=1:=by
    unfold scale;rw [←Real.exp_add];ring_nf;exact Real.exp_zero
  dsimp only
  rw [density_lap_three ud vd u v,density_lap_three ud vd u v,density_lap_three ud vd u v,density_lap_three ud vd u v]
  change _∧_∧_∧_
  rw [Et,Es,D,B]
  change scale a p*(-2*Λ*Real.exp (2*a p))+2*gradSq μ a t p = _∧_
  have H0:scale a p*(-2*Λ*Real.exp (2*a p))= -2*Λ:=by linear_combination (-2*Λ)*Z
  have H1:scale a p*(-Λ*Real.exp (2*a p)-conformalDot μ F.twist F.twist p/(2*F.axial p^4))=
      -Λ-orbitSpinSq μ F p/2:=by unfold orbitSpinSq rotationSq;change _= -Λ-scale a p*_ /2;linear_combination (-Λ)*Z
  rw [H0,H1]
  refine ⟨rfl,?_,?_,rfl⟩
  · unfold orbitSpinSq;ring
  · rw [show scale F.conformal p*(4*conformalDot μ (logRadius F) F.twist p)=4*orthoPair μ a V F.twist p by unfold orthoPair a V;ring]
    rw [Y];ring

theorem orbit_spin_weight_eq {μ:ℝ}{F:Fields}{p:Plane}(v:0<F.axial p):
    orbitSpinSq μ F p=orbitTwistWeight F p*gradSq μ F.conformal F.twist p:=by
  unfold orbitSpinSq orbitTwistWeight gradSq rotationSq
  rw [square_weight F v];ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
