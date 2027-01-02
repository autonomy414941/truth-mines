module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedEndpointSupport
import Mathlib.Tactic

/-! # Center-point upper support for the genuine squared area distance.
The same three-dimensional comparison constant is valid at radius zero
by a smooth quadratic support bounded using actual short straight paths. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Prolate
local notation "Plane" => (ℝ × ℝ)

theorem center_weighted_distance_support {μ:ℝ}(hm:μ≠0){F:Fields}{O D:Set Plane}
    (Oo:IsOpen O)(OD:O⊆D)(pos:∀z∈O,0<F.axial z)(hF:ContinuousOn (completionDensity F) D)
    {p:Plane}(hp:p∈O)(hk:ContinuousAt F.k p):
    ∃U:Plane→ℝ,U p=0 ∧ ContDiffAt ℝ 2 U p∧
      (∀ᶠ z in 𝓝 p,(finiteAreaDistance μ F D p z)^2≤U z)∧
      drift μ (orbitRadius F) U p/areaScale F p≤6∧
      conformalDot μ U U p/areaScale F p≤4*U p := by
  let U:=fun z:Plane=>(3/2:ℝ)*areaMetric μ F p (z-p) (z-p)
  have us:ContDiff ℝ ∞ U:=by unfold U areaMetric;fun_prop
  have value:U p=0:=by simp [U,areaMetric]
  have sc:0<areaScale F p:=Real.exp_pos _
  have scaleev:∀ᶠ z in 𝓝 p,areaScale F z<(3/2:ℝ)*areaScale F p:=
    (show ContinuousAt (areaScale F) p from Real.continuous_exp.continuousAt.comp (hk.const_mul 2)).tendsto.eventually
      (Iio_mem_nhds (by linarith only [sc]))
  obtain ⟨d,d0,bd⟩:=Metric.mem_nhds_iff.mp (inter_mem (Oo.mem_nhds hp) scaleev)
  have sup:∀ᶠ z in 𝓝 p,(finiteAreaDistance μ F D p z)^2≤U z:=by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self d0)] with z hz
    let γ:=fun t:ℝ=>p+t•(z-p)
    have dγ(t:ℝ):HasDerivAt γ (z-p) t:=by
      convert (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const (z-p)) using 1
      · rfl
      · simp
    have ys:ContDiff ℝ ∞ γ:=by unfold γ;fun_prop
    have g0:γ 0=p:=by simp [γ]
    have g1:γ 1=z:=by simp [γ]
    have path(t:ℝ)(ht:t∈Icc (0:ℝ) 1):γ t∈ball p d:=by
      rw [mem_ball,dist_eq_norm] at hz ⊢
      have E:γ t-p=t•(z-p):=by unfold γ;abel
      rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hz)
    have H:=area_energy_upper_distance_squared (μ:=μ) hF zero_lt_one
      (fun t _=>ys.contDiffAt.of_le (by simp))
      (fun t ht=>OD (bd (path t ht)).1) (fun t ht=>pos _ (bd (path t ht)).1)
    rw [g0,g1,one_mul] at H
    refine H.trans ?_
    rw [←show (∫_ in (0:ℝ)..1,U z)=U z by simp]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · have Eq:(fun t=>areaMetric μ F (γ t) (deriv γ t) (deriv γ t))=
          fun t=>areaMetric μ F (γ t) (z-p) (z-p):=by
        funext t;rw [(dγ t).deriv]
      rw [Eq]
      -- Only continuity of the actual length density along the trial curve
      -- is needed; the area scale is its square on the positive region.
      have C:ContinuousOn (fun t=>completionDensity F (γ t)) (Icc 0 1):=hF.comp ys.continuous.continuousOn
        (fun t ht=>OD (bd (path t ht)).1)
      have eq:EqOn (fun t=>areaMetric μ F (γ t) (z-p) (z-p))
        (fun t=>(completionDensity F (γ t))^2*(μ^2*(z-p).1*(z-p).1+(z-p).2*(z-p).2)) (Icc 0 1):=by
        intro t ht
        unfold areaMetric
        dsimp only
        rw [completionDensity_sq F (pos _ (bd (path t ht)).1)]
      have I:ContinuousOn (fun t=>areaMetric μ F (γ t) (z-p) (z-p)) (Icc (0:ℝ) 1):=
        ((C.pow 2).mul continuousOn_const).congr eq
      exact I.intervalIntegrable_of_Icc (by norm_num)
    · exact continuousOn_const.intervalIntegrable_of_Icc (by norm_num)
    · intro t ht
      rw [(dγ t).deriv]
      unfold U areaMetric
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right (bd (path t ht)).2.le
      nlinarith only [sq_nonneg (μ*(z-p).1),sq_nonneg (z-p).2]
  let T:Plane:=(0,Real.exp (-F.k p))
  have unit:areaMetric μ F p T T=1:=by
    unfold T areaMetric areaScale
    simp only [mul_zero,zero_mul,zero_add]
    rw [←pow_two,←Real.exp_nat_mul,←Real.exp_add]
    simp only [Nat.cast_ofNat,show (2:ℝ)*F.k p+2*(-F.k p)=0 by ring,Real.exp_zero]
  have jets(v:Plane):directional v U p=0 ∧
      directional v (directional v U) p=3*areaMetric μ F p v v:=by
    have J:=directional_line_jets (p:=p) (v:=v) (us.contDiffAt.of_le (by simp))
    have line:(fun e:ℝ=>U (p+e•v))=fun e=>((3/2:ℝ)*areaMetric μ F p v v)*e^2:=by
      funext e;unfold U areaMetric
      rw [show p+e•v-p=e•v by abel]
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
    rw [line] at J
    have D:(deriv (fun e:ℝ=>((3/2:ℝ)*areaMetric μ F p v v)*e^2))=
        fun e=>((3/2:ℝ)*areaMetric μ F p v v)*(2*e):=by
      funext e
      exact ((hasDerivAt_id e).pow 2 |>.const_mul ((3/2:ℝ)*areaMetric μ F p v v)).deriv.trans (by norm_num)
    rw [D] at J
    refine ⟨by simpa using J.1.symm,?_⟩
    have d:=((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul ((3/2:ℝ)*areaMetric μ F p v v)
    have d':HasDerivAt (fun e:ℝ=>((3/2:ℝ)*areaMetric μ F p v v)*(2*e))
        (((3/2:ℝ)*areaMetric μ F p v v)*(2*1)) 0:=d
    rw [d'.deriv] at J
    rw [←J.2];ring
  have hJ:=normal_frame hm unit
  have tr:=direction2_metric_trace hm unit (us.contDiffAt.of_le (by simp))
  rw [(jets T).2,(jets (rotateTangent μ T)).2,unit,hJ.1] at tr
  have dot:=direction_metric_dot hm unit (orbitRadius F) U
  rw [(jets T).1,(jets (rotateTangent μ T)).1,mul_zero,mul_zero,add_zero] at dot
  have grad:=direction_metric_dot hm unit U U
  simp only [(jets T).1,(jets (rotateTangent μ T)).1,mul_zero,add_zero] at grad
  refine ⟨U,value,us.contDiffAt.of_le (by simp),sup,?_,?_⟩
  · unfold drift;rw [add_div]
    change areaLap μ F U p+conformalDot μ (orbitRadius F) U p/orbitRadius F p/areaScale F p≤6
    rw [div_right_comm,←dot,zero_div]
    linarith only [tr]
  · rw [←grad,value,mul_zero]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
