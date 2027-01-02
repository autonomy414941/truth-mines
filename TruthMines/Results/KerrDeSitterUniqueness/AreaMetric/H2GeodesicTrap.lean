module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.H2RectangleRadial
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedHorizonRigidity
import Mathlib.Tactic

/-! # A minimizing orbit geodesic cannot touch a reflecting wall in its interior
unless the whole geodesic is contained in that wall. The argument uses
the genuine smooth geodesic ODE in either coordinate direction. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def reflectCoordinate (i:OrbitSlot)(e:ℝ)(p:Plane):Plane:=
  if i=0 then (2*e-p.1,p.2) else (p.1,2*e-p.2)

theorem coordinate_wall_derivative_zero {a:Plane→ℝ}(ha:ContDiff ℝ ∞ a)
    (i:OrbitSlot)(e:ℝ)(even:∀z:Plane,a (reflectCoordinate i e z)=a z)
    {q:Plane}(touch:planeCoordinate i q=e):
    orbitD i a q=0:=by
  fin_cases i
  · have h:q.1=e:=by simpa [planeCoordinate] using touch
    have eq:q=(e,q.2):=Prod.ext h rfl
    rw [eq]
    apply reflected_normal_derivative_zero (ha.differentiable (by simp) _)
    apply Eventually.of_forall
    intro x
    simpa [reflectCoordinate] using (even (x,q.2)).symm
  · have h:q.2=e:=by simpa [planeCoordinate] using touch
    have eq:q=(q.1,e):=Prod.ext rfl h
    rw [eq]
    apply second_normal_derivative_zero (ha.differentiable (by simp) _)
    apply Eventually.of_forall
    intro y
    simpa [reflectCoordinate] using (even (q.1,y)).symm

theorem reflected_coordinate_rigid {μ e:ℝ}{a:Plane→ℝ}(ha:ContDiff ℝ ∞ a)
    (i:OrbitSlot)(even:∀z:Plane,a (reflectCoordinate i e z)=a z)
    {I:Set ℝ}(hI:IsOpen I)(hc:IsPreconnected I){γ:ℝ→Plane}
    (reg:ContDiffOn ℝ ∞ γ I)
    (acc:∀t∈I,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) a (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t))) t)
    (side:(∀t∈I,e≤planeCoordinate i (γ t))∨(∀t∈I,planeCoordinate i (γ t)≤e))
    {t₀:ℝ}(ht₀:t₀∈I)(touch:planeCoordinate i (γ t₀)=e):
    ∀t∈I,planeCoordinate i (γ t)=e:=by
  let x:=fun t:ℝ=>planeCoordinate i (γ t)-e
  let u:=fun t:ℝ=>planeCoordinate i (deriv γ t)
  let v:=fun t:ℝ=> -(2*directional (deriv γ t) a (γ t))*u t+
    (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*inverseCoordinateWeight μ i*orbitD i a (γ t)
  have ca(t:ℝ)(ht:t∈I):ContDiffAt ℝ ∞ γ t:=reg.contDiffAt (hI.mem_nhds ht)
  have dx(t:ℝ)(ht:t∈I):HasDerivAt x (u t) t:=
    ((planeCoordinate i).hasFDerivAt.comp_hasDerivAt t ((ca t ht).differentiableAt (by simp)).hasDerivAt).sub_const e
  have du(t:ℝ)(ht:t∈I):HasDerivAt u (v t) t:=by
    have H:=(planeCoordinate i).hasFDerivAt.comp_hasDerivAt t (acc t ht)
    change HasDerivAt u _ t at H
    convert H using 1
    unfold v u
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have comp:planeCoordinate i (μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t))=
        inverseCoordinateWeight μ i*orbitD i a (γ t):=by fin_cases i <;> simp [planeCoordinate,inverseCoordinateWeight]
    rw [comp];ring
  have bd(t:ℝ)(ht:t∈I)(zero:x t=0):∃C:ℝ,0≤C∧∀ᶠ s in 𝓝 t,|v s|≤C*(|u s|+|x s|):=by
    let p:=γ t
    have pe:planeCoordinate i p=e:=sub_eq_zero.mp zero
    let B:=‖fderiv ℝ (orbitD i a) p‖+1
    have B0:0≤B:=by dsimp [B];positivity
    have G:ContDiff ℝ ∞ (orbitD i a):=(ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have E:∀ᶠ z in 𝓝 p,‖fderiv ℝ (orbitD i a) z‖<B:=
      (G.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
    obtain ⟨r,r0,rb⟩:=Metric.mem_nhds_iff.mp E
    have Z(z:Plane)(_ :z∈ball p r):orbitD i a (coordinateProjection i p z)=0:=by
      apply coordinate_wall_derivative_zero ha i e even
      have H:planeCoordinate i (coordinateProjection i p z)=planeCoordinate i p:=by fin_cases i <;> simp [coordinateProjection,planeCoordinate]
      rwa [H]
    have L:=coordinate_derivative_bound ha i r0 Z (fun q hq=>(rb hq).le)
    have ev:∀ᶠ s in 𝓝 t,γ s∈ball p r:=(ca t ht).continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self r0))
    have cv:ContinuousAt (deriv γ) t:=((ca t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))
    let A:=|2*directional (deriv γ t) a (γ t)|+1
    let D:=|(μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*inverseCoordinateWeight μ i|+1
    have A0:0≤A:=by dsimp [A];positivity
    have D0:0≤D:=by dsimp [D];positivity
    have cont:ContinuousAt (fun s:ℝ=>2*directional (deriv γ s) a (γ s)) t:=by
      have H:ContinuousAt (fun s=>fderiv ℝ a (γ s)) t:=
        (ha.contDiffAt.continuousAt_fderiv (by simp)).comp (ca t ht).continuousAt
      exact continuousAt_const.mul (H.clm_apply cv)
    have Aev:∀ᶠ s in 𝓝 t,|2*directional (deriv γ s) a (γ s)|<A:=
      cont.abs.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
    have CD:ContinuousAt (fun s:ℝ=>(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*inverseCoordinateWeight μ i) t:=
      ((continuousAt_const.mul (cv.fst.pow 2)).add (cv.snd.pow 2)).mul continuousAt_const
    have Dev:∀ᶠ s in 𝓝 t,|(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*inverseCoordinateWeight μ i|<D:=
      CD.abs.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
    refine ⟨A+D*B,by positivity,?_⟩
    filter_upwards [ev,Aev,Dev] with s hs As Ds
    have LL:=L (γ s) hs
    rw [pe] at LL
    unfold v
    calc _≤|-(2*directional (deriv γ s) a (γ s))*u s|+
      |(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*inverseCoordinateWeight μ i*orbitD i a (γ s)|:=abs_add_le _ _
         _≤A*|u s|+D*(B*|x s|):=by
           rw [abs_mul,abs_neg,abs_mul (a:=(μ^2*(deriv γ s).1^2+(deriv γ s).2^2)*inverseCoordinateWeight μ i)]
           exact add_le_add (mul_le_mul_of_nonneg_right As.le (abs_nonneg _))
             (mul_le_mul Ds.le LL (abs_nonneg _) D0)
         _≤_:=by nlinarith only [mul_nonneg A0 (abs_nonneg (x s)),mul_nonneg (mul_nonneg D0 B0) (abs_nonneg (u s))]
  have xt:x t₀=0:=sub_eq_zero.mpr touch
  rcases side with L|R
  · have H:=reflected_tangent_trap hI hc dx du (fun t ht=>sub_nonneg.mpr (L t ht)) bd ht₀ xt
    exact fun t ht=>sub_eq_zero.mp (H t ht)
  · have negs(t:ℝ)(ht:t∈I)(z:-x t=0):∃C:ℝ,0≤C∧∀ᶠ s in 𝓝 t,|-v s|≤C*(|-u s|+|-x s|):=by
      obtain ⟨C,C0,E⟩:=bd t ht (neg_eq_zero.mp z)
      exact ⟨C,C0,E.mono fun s hs=>by simpa only [abs_neg] using hs⟩
    have H:=reflected_tangent_trap hI hc
      (fun t ht=>(dx t ht).neg) (fun t ht=>(du t ht).neg)
      (fun t ht=>neg_nonneg.mpr (sub_nonpos.mpr (R t ht))) negs ht₀ (by change -x t₀=0;rw [xt,neg_zero])
    exact fun t ht=>sub_eq_zero.mp (neg_eq_zero.mp (H t ht))

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
