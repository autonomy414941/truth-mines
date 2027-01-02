module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeBernsteinEstimate
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalMeridianSeparation
import Mathlib.Tactic

/-! # Integrated all-J area-metric a priori estimates.
The rod separation, Ch'eng--Yau estimate, axial comparability and global
rotation bound are applied to the same native circle-invariant vacuum
geometry. Horizon areas are the genuine orbit integrals multiplied by 2π. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem meridian_integral_positive {F:Fields}{v a:Plane→ℝ}(vs:Continuous v)(as:Continuous a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p){x:ℝ}(hx:x∈Icc 0 Real.pi):
    0<∫y in (0:ℝ)..Real.pi,completionDensity F (x,y):=by
  have E(y:ℝ):completionDensity F (x,y)=Real.sin y*v (x,y)*Real.exp (a (x,y)):=by rw [completionDensity,V,A]
  have c:Continuous (fun y=>completionDensity F (x,y)):=by
    rw [funext E]
    exact (Real.continuous_sin.mul (vs.comp (continuous_const.prodMk continuous_id))).mul
      (Real.continuous_exp.comp (as.comp (continuous_const.prodMk continuous_id)))
  apply intervalIntegral.integral_pos Real.pi_pos c.continuousOn
  · intro y hy;rw [E]
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2) (vp _ ⟨hx,⟨hy.1.le,hy.2⟩⟩).le) (Real.exp_nonneg _)
  · refine ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
    rw [E,Real.sin_pi_div_two,one_mul]
    exact mul_pos (vp _ ⟨hx,⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩⟩) (Real.exp_pos _)

set_option maxHeartbeats 800000 in
theorem native_all_J_apriori {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ J:ℝ}(hm:0<μ)(hΛ:0<Λ)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀q∈Ωπ,∃p:X,proj (c p)=q∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)(A:F.conformal=a)
    (uvp:∀q∈Dπ,0<u q∧0<v q)
    (ur:∀x y,u (-x,y)=u (x,y)∧u (2*Real.pi-x,y)=u (x,y)∧u (x,-y)=u (x,y)∧u (x,2*Real.pi-y)=u (x,y))
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    (sr:∀x y,shift (-x,y)=shift (x,y)∧shift (2*Real.pi-x,y)=shift (x,y))
    (strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J):
    let Ab:=2*Real.pi*(∫y in (0:ℝ)..Real.pi,completionDensity F (0,y))
    let Ac:=2*Real.pi*(∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y))
    0<Ab∧0<Ac∧min Ab Ac/(2*Real.pi)≤finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)∧
    ∀p∈Ωπ,
      let d:=nearestRodDistance μ F p
      d^2*energy μ F p≤24∧(0.0296:ℝ)*Real.sqrt Λ*d≤F.axial p∧
      (F.axial p)^2≤2156*d∧F.axial p≤(2156/(0.0296:ℝ))/Real.sqrt Λ∧
      Real.sqrt (rotationSq μ F p/Real.exp (2*F.conformal p))≤
        (1.3e22:ℝ)*|J|/(Λ^2*Real.sqrt Λ*(min Ab Ac)^4):=by
  let lb:=∫y in (0:ℝ)..Real.pi,completionDensity F (0,y)
  let lc:=∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y)
  let m:=min lb lc
  have lb0:0<lb:=meridian_integral_positive vs.continuous as.continuous V A (fun z hz=>(uvp z hz).2) ⟨le_rfl,Real.pi_pos.le⟩
  have lc0:0<lc:=meridian_integral_positive vs.continuous as.continuous V A (fun z hz=>(uvp z hz).2) ⟨Real.pi_pos.le,le_rfl⟩
  have m0:0<m:=lt_min lb0 lc0
  have area:m≤finiteAreaDistance μ F Dπ (0,0) (0,Real.pi):=
    optical_meridian_separation hm S shiftEq every us vs as U V A uvp ur vr ar
  have E:min (2*Real.pi*lb) (2*Real.pi*lc)=2*Real.pi*m:=by
    rcases le_total lb lc with h|h
    · rw [min_eq_left (mul_le_mul_of_nonneg_left h (by positivity)),show m=lb from min_eq_left h]
    · rw [min_eq_right (mul_le_mul_of_nonneg_left h (by positivity)),show m=lc from min_eq_right h]
  dsimp only
  change 0<2*Real.pi*lb∧0<2*Real.pi*lc∧min (2*Real.pi*lb) (2*Real.pi*lc)/(2*Real.pi)≤_∧_
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [E];field_simp [Real.pi_pos.ne']
    exact area
  · intro p hp
    obtain ⟨E0,L,Vupper,B⟩:=native_all_j_area_metric_estimates hm hΛ S shiftEq every us vs as ys U V A
      (fun z hz=>(uvp z hz).2) vr ar yr strut0 strutπ hp
    refine ⟨E0,L,Vupper,B,?_⟩
    rw [E]
    exact native_all_j_rotation_bound hm hΛ m0 S shiftEq every us vs as ys ss U V A uvp ur vr ar yr sr strut0 strutπ Yaxis area hp

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
