module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalRadialBoundary
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmallGeodesicHalfPlane
import Mathlib.Tactic

/-! # The optical normal geodesic at an axis remains in that axis

An actual horizontal normal at a reflected axis has zero vertical
velocity. Smooth reflection forces the transverse Christoffel
force to be locally homogeneous in vertical displacement and
velocity. The ordinary short-interval uniqueness estimate for
the two zero initial values then preserves the real axis. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem optical_axis_geodesic_stays {μ edge:ℝ}{b:Plane→ℝ}(bs:ContDiff ℝ ∞ b)
    (even:∀x y:ℝ,b (x,2*edge-y)=b (x,y))
    {γ v:ℝ→Plane}
    (jets:∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt γ (v t) t∧
      HasDerivAt v (conformalAcceleration μ b (γ t) (v t)) t)
    (y0:(γ 0).2=edge)(v0:(v 0).2=0):
    ∀ᶠ t in 𝓝 (0:ℝ),(γ t).2=edge := by
  let f:=fun t=>(γ t).2-edge
  let u:=fun t=>(v t).2
  let w:=fun t=>(conformalAcceleration μ b (γ t) (v t)).2
  have df:∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt f (u t) t:=jets.mono fun t h=>h.1.snd.sub_const edge
  have du:∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt u (w t) t:=jets.mono fun t h=>h.2.snd
  have cg:=jets.self_of_nhds.1.continuousAt
  have cv:=jets.self_of_nhds.2.continuousAt
  let a:=fun q:Plane=>b (q.2,q.1)
  let L:Plane→L[ℝ]Plane:=(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have as:ContDiff ℝ ∞ a:=bs.comp (contDiff_snd.prodMk contDiff_fst)
  have eqD(q:Plane):orbitD 0 a (q.2,q.1)=orbitD 1 b q:=by
    have A:HasFDerivAt b (fderiv ℝ b q) q:=by
      change HasFDerivAt b (fderiv ℝ b q) q;exact (bs.differentiable (by simp) q).hasFDerivAt
    have B:HasFDerivAt (fun z:Plane=>(z.2,z.1)) L (q.2,q.1):=L.hasFDerivAt
    have D:HasFDerivAt a ((fderiv ℝ b q).comp L) (q.2,q.1):=A.comp (q.2,q.1) B
    unfold orbitD
    rw [D.fderiv,ContinuousLinearMap.comp_apply]
    rw [show L (planarBasis 0)=planarBasis 1 by ext <;> simp [L,planarBasis]]
  let p:Plane:=(edge,(γ 0).1)
  let G:=orbitD 0 a
  have Gs:ContDiff ℝ ∞ G:=(as.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  let B:=‖fderiv ℝ G p‖+1
  have B0:0≤B:=by dsimp [B];positivity
  have E:∀ᶠ q in 𝓝 p,‖fderiv ℝ G q‖<B:=
    (Gs.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨r,r0,rb⟩:=Metric.mem_nhds_iff.mp E
  have zero(y:ℝ)(_:(p.1,y)∈ball p r):orbitD 0 a (p.1,y)=0:=by
    exact reflected_normal_derivative_zero (as.differentiable (by simp) _)
      (Eventually.of_forall fun x=>(even y x).symm)
  have R:=reflection_derivative_bound as r0 B0 zero (fun q hq=>(rb hq).le)
  have q0:((γ 0).2,(γ 0).1)=p:=Prod.ext y0 rfl
  have nb:∀ᶠ t in 𝓝 (0:ℝ),((γ t).2,(γ t).1)∈ball p r:=
    (cg.snd.prodMk cg.fst).tendsto.eventually (by rw [q0];exact isOpen_ball.mem_nhds (mem_ball_self r0))
  let A:=|2*directional (v 0) b (γ 0)|+1
  let C:=|μ^2*(v 0).1^2+(v 0).2^2|+1
  have A0:0≤A:=by dsimp [A];positivity
  have C0:0≤C:=by dsimp [C];positivity
  have cd:ContinuousAt (fun t:ℝ=>2*directional (v t) b (γ t)) 0:=by
    have H:ContinuousAt (fun t=>fderiv ℝ b (γ t)) 0:=
      (bs.contDiffAt.continuousAt_fderiv (by simp)).comp cg
    exact continuousAt_const.mul (H.clm_apply cv)
  have AE:∀ᶠ t in 𝓝 (0:ℝ),|2*directional (v t) b (γ t)|<A:=
    cd.abs.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  have cs:ContinuousAt (fun t:ℝ=>μ^2*(v t).1^2+(v t).2^2) 0:=
    (continuousAt_const.mul (cv.fst.pow 2)).add (cv.snd.pow 2)
  have CE:∀ᶠ t in 𝓝 (0:ℝ),|μ^2*(v t).1^2+(v t).2^2|<C:=
    cs.abs.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  let M:=A+C*B
  have M0:0≤M:=by dsimp [M];positivity
  have bd:∀ᶠ t in 𝓝 (0:ℝ),|w t|≤M*(|u t|+|f t|):=by
    filter_upwards [nb,AE,CE] with t ht ha hc
    have F:|orbitD 1 b (γ t)|≤B*|f t|:=by
      rw [←eqD (γ t)]
      exact R _ ht
    change |-(2*directional (v t) b (γ t))*u t+
      (μ^2*(v t).1^2+(v t).2^2)*orbitD 1 b (γ t)|≤_
    calc _≤|-(2*directional (v t) b (γ t))*u t|+
        |(μ^2*(v t).1^2+(v t).2^2)*orbitD 1 b (γ t)|:=abs_add_le _ _
      _≤A*|u t|+C*(B*|f t|):=by
        rw [abs_mul,abs_mul,abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_right ha.le (abs_nonneg _))
          ((mul_le_mul_of_nonneg_right hc.le (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left F C0))
      _≤M*(|u t|+|f t|):=by
        dsimp [M]
        nlinarith only [mul_nonneg A0 (abs_nonneg (f t)),mul_nonneg (mul_nonneg C0 B0) (abs_nonneg (u t))]
  obtain ⟨R₀,Rpos,RB⟩:=Metric.mem_nhds_iff.mp ((df.and du).and bd)
  let δ:=min (R₀/2) (1/(4*(M+1)))
  have δ0:0<δ:=lt_min (half_pos Rpos) (by positivity)
  have δR:δ<R₀:=(min_le_left _ _).trans_lt (half_lt_self Rpos)
  have cap:δ*(4*(M+1))≤1:=(le_div_iff₀ (by positivity:0<4*(M+1))).mp (min_le_right _ _)
  have len:δ-(-δ)≤1:=by
    nlinarith only [cap,mul_nonneg δ0.le M0,δ0]
  have tiny:(δ-(-δ))*(2*M)<1:=by nlinarith only [cap,δ0]
  have inc(t:ℝ)(ht:t∈Icc (-δ) δ):
      (HasDerivAt f (u t) t∧HasDerivAt u (w t) t)∧|w t|≤M*(|u t|+|f t|):=by
    apply RB
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt δR
  have mid:(0:ℝ)∈Icc (-δ) δ:=⟨neg_nonpos.mpr δ0.le,δ0.le⟩
  have H:=short_zero_pair_rigidity (neg_lt_self δ0) len M0 tiny
    (fun t ht=>(inc t ht).1.1) (fun t ht=>(inc t ht).1.2)
    (fun t ht=>(inc t ht).2) mid mid (sub_eq_zero.mpr y0) v0
  have hwin:∀ᶠ t in 𝓝 (0:ℝ),t∈Ioo (-δ) δ:=Ioo_mem_nhds (neg_lt_zero.mpr δ0) δ0
  exact hwin.mono fun t ht=>sub_eq_zero.mp (H t (Ioo_subset_Icc_self ht))

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
