module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RectangularGeodesic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedTangentTrap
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
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => (ℝ × ℝ)

/-- The reflected horizon equation has homogeneous normal acceleration near
each regular horizon point. This estimate holds on either side and is
also applicable to the end of a closed minimizing segment. -/
theorem reflected_horizon_acceleration_bound {μ edge c d:ℝ}{k:Plane→ℝ}
    (hk:ContDiffOn ℝ ∞ k ((univ:Set ℝ)×ˢIoo c d))
    (even:∀x y:ℝ,y∈Ioo c d→k (2*edge-x,y)=k (x,y))
    {γ:ℝ→Plane}{t:ℝ}(reg:ContDiffAt ℝ ∞ γ t)
    (yr:(γ t).2∈Ioo c d)(touch:(γ t).1=edge):
    let x:=fun s:ℝ=>(γ s).1-edge
    let u:=fun s:ℝ=>(deriv γ s).1
    let v:=fun s:ℝ=>-(2*directional (deriv γ s) k (γ s))*u s+
      (μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*((μ⁻¹)^2*orbitD 0 k (γ s))
    ∃C:ℝ,0≤C∧(∀ᶠ s in 𝓝 t,|v s|≤C*(|u s|+|x s|)):=by
  dsimp only
  let x:=fun t:ℝ=>(γ t).1-edge
  let u:=fun t:ℝ=>(deriv γ t).1
  let v:=fun t:ℝ=>-(2*directional (deriv γ t) k (γ t))*u t+
    (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*((μ⁻¹)^2*orbitD 0 k (γ t))
  let p:=γ t
  let Ω:=(univ:Set ℝ)×ˢIoo c d
  have oΩ:IsOpen Ω:=isOpen_univ.prod isOpen_Ioo
  have pΩ:p∈Ω:=⟨mem_univ _,yr⟩
  have pe:p.1=edge:=touch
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
    (reg).continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self r0))
  have ea(s:ℝ)(hs:γ s∈ball p r):a=ᶠ[𝓝 (γ s)] k:=
    (show ∀ᶠ z in 𝓝 (γ s),z∈ball p r from isOpen_ball.mem_nhds hs).mono eq
  have cv:ContinuousAt (deriv γ) t:=((reg).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))
  let A:=|2*directional (deriv γ t) a p|+1
  let D:=|(μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*(μ⁻¹)^2|+1
  have A0:0≤A:=by dsimp [A];positivity
  have D0:0≤D:=by dsimp [D];positivity
  have cont:ContinuousAt (fun s:ℝ=>2*directional (deriv γ s) a (γ s)) t:=by
    have H:ContinuousAt (fun s=>fderiv ℝ a (γ s)) t:=
      (ha.contDiffAt.continuousAt_fderiv (by simp)).comp (reg).continuousAt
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
      ∃C:ℝ,0≤C∧(∀ᶠ s in 𝓝 t,|v s|≤C*(|u s|+|x s|)):=
    reflected_horizon_acceleration_bound (μ:=μ) hk even (ca t ht) (yr t ht) (sub_eq_zero.mp zero)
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


/-- A smooth solution confined to the positive half-plane until its first
contact has strictly inward normal velocity toward the boundary. -/
theorem terminal_normal_negative {r:ℝ}(hr:0<r){f u v:ℝ→ℝ}
    (df:∀t∈Icc 0 r,HasDerivAt f (u t) t)
    (du:∀t∈Icc 0 r,HasDerivAt u (v t) t)
    (pos:∀t∈Ico 0 r,0<f t)(zero:f r=0)
    {C:ℝ}(C0:0≤C)(bound:∀ᶠ s in 𝓝 r,|v s|≤C*(|u s|+|f s|)):
    u r<0 := by
  have endpoint:r∈Icc 0 r:=⟨hr.le,le_rfl⟩
  by_contra! h
  rcases eq_or_lt_of_le h with z|positive
  · obtain ⟨b,b0,bb⟩:=Metric.mem_nhds_iff.mp bound
    let δ:=min (min (b/2) (r/2)) (1/(4*(C+1)))
    have δ0:0<δ:=lt_min (lt_min (half_pos b0) (half_pos hr)) (by positivity)
    have δb:δ<b:=((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self b0)
    have δr:δ<r:=((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)
    have den:0<4*(C+1):=by positivity
    have δC:δ*(4*(C+1))≤1:=(le_div_iff₀ den).mp (min_le_right _ _)
    have inc:Icc (r-δ) r⊆Icc 0 r:=fun t ht=>⟨by linarith only [δr,ht.1],ht.2⟩
    have tiny:(r-(r-δ))*(2*C)<1:=by
      nlinarith only [δC,mul_pos δ0 (show 0<(4:ℝ) by norm_num)]
    have len:r-(r-δ)≤1:=by nlinarith only [δC,mul_nonneg δ0.le C0]
    have bd(t:ℝ)(ht:t∈Icc (r-δ) r):|v t|≤C*(|u t|+|f t|):=by
      apply bb
      rw [mem_ball,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2,δ0]⟩ : |t-r|≤δ).trans_lt δb
    have ep:r∈Icc (r-δ) r:=⟨by linarith only [δ0],le_rfl⟩
    have rig:=short_zero_pair_rigidity (show r-δ<r by linarith only [δ0]) len C0 tiny
      (fun t ht=>df t (inc ht)) (fun t ht=>du t (inc ht)) bd ep ep zero z.symm
    exact (pos (r-δ) ⟨by linarith only [δr],by linarith only [δ0]⟩).ne'
      (rig (r-δ) ⟨le_rfl,by linarith only [δ0]⟩)
  · have V:∀ᶠ t in 𝓝 r,0<u t:=(du r endpoint).continuousAt.tendsto.eventually (eventually_gt_nhds positive)
    obtain ⟨b,b0,bb⟩:=Metric.mem_nhds_iff.mp V
    let δ:=min (b/2) (r/2)
    have δ0:0<δ:=lt_min (half_pos b0) (half_pos hr)
    have δb:δ<b:=(min_le_left _ _).trans_lt (half_lt_self b0)
    have δr:δ<r:=(min_le_right _ _).trans_lt (half_lt_self hr)
    have inc:Icc (r-δ) r⊆Icc 0 r:=fun t ht=>⟨by linarith only [δr,ht.1],ht.2⟩
    obtain ⟨t,ht,H⟩:=exists_deriv_eq_slope f (show r-δ<r by linarith only [δ0])
      (fun s hs=>(df s (inc hs)).continuousAt.continuousWithinAt)
      (fun s hs=>(df s (inc (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt)
    rw [(df t (inc (Ioo_subset_Icc_self ht))).deriv,zero,zero_sub] at H
    have ut:0<u t:=bb (by
      rw [mem_ball,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2,δ0]⟩ : |t-r|≤δ).trans_lt δb)
    have ft:0<f (r-δ):=pos _ ⟨by linarith only [δr],by linarith only [δ0]⟩
    rw [H] at ut
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos ft) (by linarith only [δ0])).not_gt ut

theorem reflected_horizon_terminal_nonzero {μ edge c d:ℝ}{k:Plane→ℝ}
    (hk:ContDiffOn ℝ ∞ k ((univ:Set ℝ)×ˢIoo c d))
    (even:∀x y:ℝ,y∈Ioo c d→k (2*edge-x,y)=k (x,y))
    {γ:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J){r:ℝ}(hr:0<r)(inc:Icc 0 r⊆J)
    (reg:ContDiffOn ℝ ∞ γ J)
    (acc:∀t∈Icc 0 r,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) k (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 k (γ t),orbitD 1 k (γ t))) t)
    (yr:(γ r).2∈Ioo c d)(touch:(γ r).1=edge):
    ((∀t∈Ico 0 r,edge<(γ t).1)→(deriv γ r).1<0) ∧
    ((∀t∈Ico 0 r,(γ t).1<edge)→0<(deriv γ r).1) := by
  let x:=fun t:ℝ=>(γ t).1-edge
  let u:=fun t:ℝ=>(deriv γ t).1
  let v:=fun t:ℝ=>-(2*directional (deriv γ t) k (γ t))*u t+
    (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*((μ⁻¹)^2*orbitD 0 k (γ t))
  have ca(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ γ t:=reg.contDiffAt (Jo.mem_nhds (inc ht))
  have dx(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt x (u t) t:=
    (((ca t ht).differentiableAt (by simp)).hasDerivAt.fst).sub_const edge
  have du(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt u (v t) t:=(acc t ht).fst
  have zero:x r=0:=sub_eq_zero.mpr touch
  obtain ⟨C,C0,bd⟩:=reflected_horizon_acceleration_bound (μ:=μ) hk even (ca r ⟨hr.le,le_rfl⟩) yr touch
  constructor
  · intro L
    exact terminal_normal_negative hr dx du (fun t ht=>sub_pos.mpr (L t ht)) zero C0 bd
  · intro R
    have H:=terminal_normal_negative hr (fun t ht=>(dx t ht).neg) (fun t ht=>(du t ht).neg)
      (fun t ht=>neg_pos.mpr (sub_neg.mpr (R t ht))) (show -x r=0 by rw [zero,neg_zero]) C0
      (show ∀ᶠ s in 𝓝 r,|-v s|≤C*(|-u s|+|-x s|) from bd.mono fun s hs=>by simpa only [abs_neg] using hs)
    exact neg_lt_zero.mp H

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
