module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.RectangularGeodesic
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.ReflectedTangentTrap
import Mathlib.Tactic

/-! # A regular reflected horizon cannot be touched and left

The true geodesic equation and evenness supply the locally
homogeneous estimate for the normal component. The derivative
vanishes at a boundary minimum; uniqueness then propagates contact
over the connected regular segment. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

local notation "Plane" => (ℝ × ℝ)

theorem reflected_horizon_coordinate_rigid {μ edge c d:ℝ}{k:Plane→ℝ}
    (hk:ContDiffOn ℝ ∞ k ((univ:Set ℝ)×ˢIoo c d))
    (even:∀x y:ℝ,y∈Ioo c d→k (2*edge-x,y)=k (x,y))
    {I:Set ℝ}(hI:IsOpen I)(hc:IsPreconnected I){γ:ℝ→Plane}
    (reg:ContDiffOn ℝ ∞ γ I)
    (yr:∀t∈I,(γ t).2∈Ioo c d)
    (acc:∀t∈I,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) k (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 k (γ t),orbitD 1 k (γ t))) t)
    (side: (∀t∈I,edge≤(γ t).1) ∨ (∀t∈I,(γ t).1≤edge))
    {t₀:ℝ}(ht₀:t₀∈I)(touch:(γ t₀).1=edge):
    ∀t∈I,(γ t).1=edge := by
  let x:=fun t:ℝ=>(γ t).1-edge
  let u:=fun t:ℝ=>(deriv γ t).1
  let v:=fun t:ℝ=>-(2*directional (deriv γ t) k (γ t))*u t+
    (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*((μ⁻¹)^2*orbitD 0 k (γ t))
  have ca(t:ℝ)(ht:t∈I):ContDiffAt ℝ ∞ γ t:=reg.contDiffAt (hI.mem_nhds ht)
  have dx(t:ℝ)(ht:t∈I):HasDerivAt x (u t) t:=
    (((ca t ht).differentiableAt (by simp)).hasDerivAt.fst).sub_const edge
  have du(t:ℝ)(ht:t∈I):HasDerivAt u (v t) t:=(acc t ht).fst
  have bound(t:ℝ)(ht:t∈I)(zero:x t=0):
      ∃C:ℝ,0≤C∧(∀ᶠ s in 𝓝 t,|v s|≤C*(|u s|+|x s|)):=by
    let p:=γ t
    let Ω:=(univ:Set ℝ)×ˢIoo c d
    have oΩ:IsOpen Ω:=isOpen_univ.prod isOpen_Ioo
    have pΩ:p∈Ω:=⟨mem_univ _,yr t ht⟩
    have pe:p.1=edge:=sub_eq_zero.mp zero
    obtain ⟨a,ha,same⟩:=local_smooth_extension oΩ hk pΩ
    let G:=orbitD 0 a
    have Gs:ContDiff ℝ ∞ G:=(ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    let B:=‖fderiv ℝ G p‖+1
    have B0:0≤B:=by dsimp [B];positivity
    have E:∀ᶠ z in 𝓝 p,‖fderiv ℝ G z‖<B:=
      (Gs.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually
        (eventually_lt_nhds (lt_add_one _))
    obtain ⟨r,r0,rb⟩:=Metric.mem_nhds_iff.mp
      (inter_mem (oΩ.mem_nhds pΩ) (inter_mem same E))
    have eq:EqOn a k (ball p r):=fun z hz=>(rb hz).2.1
    have zD(y:ℝ)(hy:(p.1,y)∈ball p r):orbitD 0 a (p.1,y)=0:=by
      have Y:y∈Ioo c d:=(rb hy).1.2
      have U:ContinuousAt (fun x:ℝ=>(x,y)) p.1:=(continuous_id.prodMk continuous_const).continuousAt
      have V:ContinuousAt (fun x:ℝ=>(2*p.1-x,y)) p.1:=
        ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt
      have H:ball p r∈𝓝 ((fun x:ℝ=>(2*p.1-x,y)) p.1):=by
        simp only [show 2*p.1-p.1=p.1 by ring];exact isOpen_ball.mem_nhds hy
      apply reflected_normal_derivative_zero (ha.differentiable (by simp) _)
      filter_upwards [U.tendsto.eventually (isOpen_ball.mem_nhds hy),V.tendsto.eventually H] with x hx hx'
      rw [eq hx,eq hx',pe,even x y Y]
    have normal:=reflection_derivative_bound ha r0 B0 zD (fun z hz=>(rb hz).2.2.le)
    have inv:∀ᶠ s in 𝓝 t,γ s∈ball p r:=
      (ca t ht).continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self r0))
    have ea(s:ℝ)(hs:γ s∈ball p r):a=ᶠ[𝓝 (γ s)] k:=
      (show ∀ᶠ z in 𝓝 (γ s),z∈ball p r from isOpen_ball.mem_nhds hs).mono eq
    have cv:ContinuousAt (deriv γ) t:=((ca t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))
    let A:=|2*directional (deriv γ t) a p|+1
    let D:=|(μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*(μ⁻¹)^2|+1
    have A0:0≤A:=by dsimp [A];positivity
    have D0:0≤D:=by dsimp [D];positivity
    have cont:ContinuousAt (fun s:ℝ=>2*directional (deriv γ s) a (γ s)) t:=by
      have H:ContinuousAt (fun s=>fderiv ℝ a (γ s)) t:=
        (ha.contDiffAt.continuousAt_fderiv (by simp)).comp (ca t ht).continuousAt
      exact continuousAt_const.mul (H.clm_apply cv)
    have Aev:∀ᶠ s in 𝓝 t,|2*directional (deriv γ s) a (γ s)|<A:=
      cont.abs.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
    have CD:ContinuousAt (fun s:ℝ=>(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*(μ⁻¹)^2) t:=
      ((continuousAt_const.mul (cv.fst.pow 2)).add (cv.snd.pow 2)).mul continuousAt_const
    have Dev:∀ᶠ s in 𝓝 t,|(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*(μ⁻¹)^2|<D:=
      CD.abs.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
    let C:=A+D*B
    refine ⟨C,by dsimp [C];positivity,?_⟩
    filter_upwards [inv,Aev,Dev] with s hs As Ds
    have eqd:=directional_congr (deriv γ s) (ea s hs)
    have eqn:=directional_congr (planarBasis 0) (ea s hs)
    have U:|orbitD 0 k (γ s)|≤B*|x s|:=by
      change directional (planarBasis 0) a (γ s)=directional (planarBasis 0) k (γ s) at eqn
      rw [←show orbitD 0 a (γ s)=orbitD 0 k (γ s) from eqn]
      simpa only [pe,x] using normal (γ s) hs
    change |-(2*directional (deriv γ s) k (γ s))*u s+
      (μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*((μ⁻¹)^2*orbitD 0 k (γ s))|≤_
    rw [←eqd]
    calc _ ≤ |-(2*directional (deriv γ s) a (γ s))*u s| +
        |(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*((μ⁻¹)^2*orbitD 0 k (γ s))| := abs_add_le _ _
      _ = |-(2*directional (deriv γ s) a (γ s))| * |u s| +
        |(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*(μ⁻¹)^2| * |orbitD 0 k (γ s)| := by
          rw [←mul_assoc (μ^2*(deriv γ s).1^2+(deriv γ s).2^2) ((μ⁻¹)^2) (orbitD 0 k (γ s))]
          simp only [abs_mul,mul_assoc]
      _≤A*|u s|+D*(B*|x s|):=by
        rw [abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_right As.le (abs_nonneg _))
          ((mul_le_mul_of_nonneg_right Ds.le (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left U D0))
      _≤C*(|u s|+|x s|):=by
        dsimp [C]
        nlinarith only [mul_nonneg A0 (abs_nonneg (x s)),
          mul_nonneg (mul_nonneg D0 B0) (abs_nonneg (u s))]
  have xt:x t₀=0:=sub_eq_zero.mpr touch
  rcases side with L|R
  · have H:=reflected_tangent_trap hI hc dx du (fun t ht=>sub_nonneg.mpr (L t ht)) bound ht₀ xt
    exact fun t ht=>sub_eq_zero.mp (H t ht)
  · have negs(t:ℝ)(ht:t∈I)(z:-x t=0):
        ∃C:ℝ,0≤C∧(∀ᶠ s in 𝓝 t,|-v s|≤C*(|-u s|+|-x s|)):=by
      obtain ⟨C,C0,E⟩:=bound t ht (neg_eq_zero.mp z)
      exact ⟨C,C0,E.mono fun s hs=>by simpa only [abs_neg] using hs⟩
    have H:=reflected_tangent_trap hI hc
      (fun t ht=>(dx t ht).neg) (fun t ht=>(du t ht).neg)
      (fun t ht=>neg_nonneg.mpr (sub_nonpos.mpr (R t ht))) negs ht₀ (by change -x t₀=0;rw [xt,neg_zero])
    exact fun t ht=>sub_eq_zero.mp (neg_eq_zero.mp (H t ht))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
