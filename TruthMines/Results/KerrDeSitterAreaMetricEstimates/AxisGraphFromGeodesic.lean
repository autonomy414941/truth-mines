module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisTransverseInverse
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisEndpointGraph
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.SignedAxisGraph
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisMomentum
import Mathlib.Tactic

/-! # Smooth signed axis chart of the actual minimizing geodesic

No smooth endpoint is assigned to a distance parametrization at
a collapsed axis. Bounded tangential momentum gives the endpoint
and transverse monotonicity. The true inverse graph satisfies the
singular Euler--Lagrange equation; integrating its momentum and
reflecting it supplies a genuine smooth graph across the axis. -/
@[expose] public noncomputable section
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

local notation "Plane" => (ℝ × ℝ)

private theorem continuous_right_endpoint {f:ℝ→ℝ}{l r:ℝ}(_r0:0<r)
    (cf:ContinuousOn f (Ioo 0 r))(lim:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 l))(value:f 0=l):
    ContinuousOn f (Ico 0 r):=by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with z|p
  · subst s
    rw [Metric.continuousWithinAt_iff]
    intro ε e0
    have E:∀ᶠ t in 𝓝[>] (0:ℝ),dist (f t) l<ε:=
      lim.eventually (Metric.ball_mem_nhds _ e0)
    obtain ⟨U,U0,E0⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp E
    obtain ⟨δ,d0,Db⟩:=Metric.mem_nhds_iff.mp U0
    refine ⟨δ,d0,fun t ht near=>?_⟩
    rw [value]
    rcases eq_or_lt_of_le ht.1 with h|h
    · rw [←h,value,dist_self];exact e0
    · exact E0 ⟨Db near,h⟩
  · have W:Ioo (0:ℝ) r∈𝓝 s:=isOpen_Ioo.mem_nhds ⟨p,hs.2⟩
    exact ((cf s ⟨p,hs.2⟩).continuousAt W).continuousWithinAt

private theorem endpoint_parameter_right {r:ℝ}{η:ℝ→ℝ}(r0:0<r)
    (η0:∀y∈Ioo 0 r,0<η y)(lim:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto η (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨lim,?_⟩
  have D:∀ᶠ y in 𝓝[>] (0:ℝ),y∈Ioo 0 r:=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds r0).filter_mono nhdsWithin_le_nhds)
  exact D.mono η0

theorem actual_axis_graph {μ a b c C B δ:ℝ}(hm:0<μ)(δ0:0<δ)(c0:0<c)
    (C0:0<C)(B0:0≤B){F:Fields}{H:Plane→ℝ}(hH:ContDiff ℝ ∞ H)
    (even:∀x y:ℝ,H (x,-y)=H (x,y))
    (axisPos:∀x∈Icc a b,0<H (x,0))
    {γ:ℝ→Plane}(reg:∀t∈Ioo 0 δ,ContDiffAt ℝ ∞ γ t)
    (inside:∀t∈Ioo 0 δ,(γ t).1∈Icc a b∧0<(γ t).2)
    (limY:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0))
    (pos:∀t∈Ioo 0 δ,0<F.axial (γ t))
    (factor:∀t∈Ioo 0 δ,F.k=ᶠ[𝓝 (γ t)] fun z=>Real.log z.2+Real.log (H z))
    (density:∀t∈Ioo 0 δ,completionDensity F (γ t)=(γ t).2*H (γ t))
    (Wlo:∀t∈Ioo 0 δ,c*(γ t).2≤completionDensity F (γ t))
    (Whi:∀t∈Ioo 0 δ,completionDensity F (γ t)≤C*(γ t).2)
    (distance:∀t∈Ioo 0 δ,t≤C*(γ t).2^2/2)
    (hbound:∀t∈Ioo 0 δ,|orbitD 0 H (γ t)/H (γ t)|≤B)
    (energy:∀t∈Ioo 0 δ,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 δ,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t):
    ∃(x₀ r:ℝ)(X U η:ℝ→ℝ), 0<r∧x₀∈Icc a b∧X 0=x₀∧U 0=0∧
      ContDiffOn ℝ ∞ X (Ioo (-r) r)∧ContDiffOn ℝ ∞ U (Ioo (-r) r)∧
      Function.Even X∧Function.Odd U∧Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0)∧
      Tendsto (fun t=>(γ t).1) (𝓝[>] (0:ℝ)) (𝓝 x₀)∧
      ∀s∈Ioo 0 r, η s∈Ioo 0 δ∧γ (η s)=(X s,s)∧
        0<H (X s,s)∧|U s|<1∧
        HasDerivAt η (s*H (X s,s)/Real.sqrt (1-(U s)^2)) s∧
        HasDerivAt X (graphSlope μ (axisGraphJet X U s)) s∧
        HasDerivAt (graphMomentum H X U) (s*graphSource μ H (axisGraphJet X U s)) s := by
  let I:=Ioo 0 δ
  let x:=fun t:ℝ=>(γ t).1
  let y:=fun t:ℝ=>(γ t).2
  let W:=fun t:ℝ=>completionDensity F (γ t)
  let dx:=fun t:ℝ=>(deriv γ t).1
  let dy:=fun t:ℝ=>(deriv γ t).2
  let P:=axialMomentum μ F γ
  let dP:=fun t:ℝ=>orbitD 0 H (γ t)/H (γ t)
  have xd(t:ℝ)(ht:t∈I):HasDerivAt x (dx t) t:=((reg t ht).differentiableAt (by simp)).hasDerivAt.fst
  have yd(t:ℝ)(ht:t∈I):HasDerivAt y (dy t) t:=((reg t ht).differentiableAt (by simp)).hasDerivAt.snd
  have ys:ContDiffOn ℝ ∞ y I:=fun t ht=>(reg t ht).snd.contDiffWithinAt
  have ydc:ContinuousOn dy I:=fun t ht=>(((reg t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))).snd.continuousWithinAt
  have Wp(t:ℝ)(ht:t∈I):0<W t:=(mul_pos c0 (inside t ht).2).trans_le (Wlo t ht)
  have Hpos(t:ℝ)(ht:t∈I):0<H (γ t):=by
    have E:=density t ht
    have T:=Wp t ht
    change 0<completionDensity F (γ t) at T
    rw [E] at T
    exact pos_of_mul_pos_right T (inside t ht).2.le
  have unit(t:ℝ)(ht:t∈I):W t^2*(μ^2*(dx t)^2+(dy t)^2)=1:=by
    rw [show W t^2=areaScale F (γ t) from completionDensity_sq F (pos t ht)]
    have E:=energy t ht
    change areaScale F (γ t)*(μ^2*(deriv γ t).1*(deriv γ t).1+(deriv γ t).2*(deriv γ t).2)=1 at E
    simpa only [dx,dy,pow_two,mul_assoc] using E
  have Pval(t:ℝ)(ht:t∈I):P t=(W t)^2*μ^2*dx t:=by
    rw [show W t^2=areaScale F (γ t) from completionDensity_sq F (pos t ht)]
    rfl
  have Ps(t:ℝ)(ht:t∈I):|P t|≤μ*W t:=axialMomentum_bound hm (pos t ht) (energy t ht)
  have Pd(t:ℝ)(ht:t∈I):HasDerivAt P (dP t) t:=by
    have kd:DifferentiableAt ℝ F.k (γ t):=
      (((contDiffAt_snd.log (inside t ht).2.ne').add
        (hH.contDiffAt.log (Hpos t ht).ne')).differentiableAt (by simp)).congr_of_eventuallyEq (factor t ht)
    rw [show dP t=orbitD 0 F.k (γ t) from (axialMomentum_rate_factor
      (hH.differentiable (by simp) _) (Hpos t ht) (inside t ht).2 (factor t ht)).symm]
    exact axialMomentum_derivative hm.ne' ((reg t ht).differentiableAt (by simp)) kd (energy t ht) (acc t ht)
  obtain ⟨x₀,ε,e0,εδ,xlim,slope⟩:=collapsed_endpoint_graph_control hm c0 C0 B0 δ0
    xd yd ydc (fun t ht=>(inside t ht).2) limY distance Wlo Whi unit Pval Ps Pd hbound
  have sub:Ioo 0 ε⊆I:=fun t ht=>⟨ht.1,ht.2.trans_le εδ⟩
  have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈I:=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds δ0).filter_mono nhdsWithin_le_nhds)
  have x₀mem:x₀∈Icc a b:=isClosed_Icc.mem_of_tendsto xlim (win.mono fun t ht=>(inside t ht).1)
  let t₀:=ε/2
  have t₀mem:t₀∈Ioo 0 ε:=⟨half_pos e0,half_lt_self e0⟩
  let r:=y t₀
  have r0:0<r:=(inside t₀ (sub t₀mem)).2
  let J:=Ioo 0 r
  let η:=invFunOn y (Ioo 0 t₀)
  have invert:=true_axis_transverse_inverse e0 t₀mem (ys.mono sub)
    (fun t ht=>(inside t (sub ht)).2)
    (fun t ht=>by rw [(yd t (sub ht)).deriv];exact (slope t ht).1) limY
  dsimp only at invert
  have en(s:ℝ)(hs:s∈J):η s∈Ioo 0 ε:=by
    have T:=invert.1 hs
    exact ⟨T.1,T.2.trans t₀mem.2⟩
  have ee(s:ℝ)(hs:s∈J):η s∈I:=sub (en s hs)
  have yin(s:ℝ)(hs:s∈J):y (η s)=s:=invert.2.1 hs
  have ηs(s:ℝ)(hs:s∈J):ContDiffAt ℝ ∞ η s:=
    invert.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have dη(s:ℝ)(hs:s∈J):HasDerivAt η (dy (η s))⁻¹ s:=by
    have A:=invert.2.2.2.1 s hs
    rw [(yd _ (ee s hs)).deriv] at A
    exact A
  have ηlim:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0):=invert.2.2.2.2
  have ηright:=endpoint_parameter_right r0 (fun s hs=>(en s hs).1) ηlim
  let X0:=fun s:ℝ=>if s=0 then x₀ else x (η s)
  let U0:=fun s:ℝ=>if s=0 then 0 else μ*W (η s)*dx (η s)
  have Xeq(s:ℝ)(hs:s∈J):X0 s=x (η s):=ite_eq_right hs.1.ne'
  have Ueq(s:ℝ)(hs:s∈J):U0 s=μ*W (η s)*dx (η s):=ite_eq_right hs.1.ne'
  have pair(s:ℝ)(hs:s∈J):γ (η s)=(X0 s,s):=Prod.ext (Xeq s hs).symm (yin s hs)
  have hp(s:ℝ)(hs:s∈J):0<H (X0 s,s):=by rw [←pair s hs];exact Hpos _ (ee s hs)
  have w(s:ℝ)(hs:s∈J):W (η s)=s*H (X0 s,s):=by
    change completionDensity F (γ (η s))=s*H (X0 s,s)
    rw [density _ (ee s hs),pair s hs]
  have slope_eq(s:ℝ)(hs:s∈J):|U0 s|<1∧Real.sqrt (1-(U0 s)^2)=W (η s)*dy (η s)∧
      dx (η s)/dy (η s)=U0 s/(μ*Real.sqrt (1-(U0 s)^2)):=by
    rw [Ueq s hs]
    exact actual_graph_slope hm (Wp _ (ee s hs)) (slope _ (en s hs)).1 (unit _ (ee s hs))
  have xjet(s:ℝ)(hs:s∈J):HasDerivAt X0 (graphSlope μ (axisGraphJet X0 U0 s)) s:=by
    have E:X0=ᶠ[𝓝 s] fun z=>x (η z):=
      (show ∀ᶠ z in 𝓝 s,z∈J from isOpen_Ioo.mem_nhds hs).mono fun z hz=>Xeq z hz
    have T:HasDerivAt (fun z=>x (η z)) (dx (η s)/dy (η s)) s:=by
      rw [div_eq_mul_inv]
      change HasDerivAt (x ∘ η) _ s
      exact (xd _ (ee s hs)).comp s (dη s hs)
    rw [(slope_eq s hs).2.2] at T
    exact T.congr_of_eventuallyEq E
  have uj(s:ℝ)(hs:s∈J):DifferentiableAt ℝ U0 s:=by
    have E:U0=ᶠ[𝓝 s] fun z=>μ*W (η z)*dx (η z):=
      (show ∀ᶠ z in 𝓝 s,z∈J from isOpen_Ioo.mem_nhds hs).mono fun z hz=>Ueq z hz
    have Wreg:DifferentiableAt ℝ (fun z=>W (η z)) s:=by
      have A: (fun z=>W (η z))=ᶠ[𝓝 s] fun z=>z*H (X0 z,z):=
        (show ∀ᶠ z in 𝓝 s,z∈J from isOpen_Ioo.mem_nhds hs).mono fun z hz=>w z hz
      have D: DifferentiableAt ℝ (fun z=>z*H (X0 z,z)) s:=
        differentiableAt_id.mul ((hH.differentiable (by simp) _).comp s
          ((xjet s hs).differentiableAt.prodMk differentiableAt_id))
      exact D.congr_of_eventuallyEq A
    have dX:DifferentiableAt ℝ (fun z=>dx (η z)) s:=
      (((reg _ (ee s hs)).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).fst.comp s
        ((ηs s hs).differentiableAt (by simp))
    exact (((differentiableAt_const μ).mul Wreg).mul dX).congr_of_eventuallyEq E
  have mom(s:ℝ)(hs:s∈J):HasDerivAt (graphMomentum H X0 U0)
      (s*graphSource μ H (axisGraphJet X0 U0 s)) s:=by
    have E:graphMomentum H X0 U0=ᶠ[𝓝 s] fun z=>P (η z)/μ:=by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
      rw [graphMomentum,Ueq z hz,←w z hz,Pval _ (ee z hz)]
      field_simp [hm.ne']
    have D:HasDerivAt (fun z=>P (η z)/μ) (dP (η s)/dy (η s)/μ) s:=by
      rw [show dP (η s)/dy (η s)/μ=(dP (η s)*(dy (η s))⁻¹)/μ by rfl]
      change HasDerivAt (fun z=>(P ∘ η) z/μ) _ s
      exact ((Pd _ (ee s hs)).comp s (dη s hs)).div_const μ
    have Hsource:=actual_graph_source (Hx:=orbitD 0 H (X0 s,s)) hm hs.1 (hp s hs) (slope _ (en s hs)).1 (w s hs) (unit _ (ee s hs))
    change (orbitD 0 H (X0 s,s)/H (X0 s,s))/dy (η s)/μ=
      s*orbitD 0 H (X0 s,s)/(μ*Real.sqrt (1-(μ*W (η s)*dx (η s))^2)) at Hsource
    change HasDerivAt _ ((orbitD 0 H (γ (η s))/H (γ (η s)))/dy (η s)/μ) s at D
    rw [pair s hs,Hsource,←Ueq s hs] at D
    convert D.congr_of_eventuallyEq E using 1
    dsimp [graphSource,axisGraphJet]
    ring
  have ηjet(s:ℝ)(hs:s∈J):HasDerivAt η (s*H (X0 s,s)/Real.sqrt (1-(U0 s)^2)) s:=by
    have E:Real.sqrt (1-(U0 s)^2)=s*H (X0 s,s)*dy (η s):=by rw [←w s hs];exact (slope_eq s hs).2.1
    rw [E]
    convert dη s hs using 1
    field_simp [hs.1.ne',(hp s hs).ne',(slope _ (en s hs)).1.ne']
  have Xlim:Tendsto X0 (𝓝[>] (0:ℝ)) (𝓝 x₀):=
    (xlim.comp ηright).congr' ((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioi 0 from self_mem_nhdsWithin).mono
      fun s hs=> (ite_eq_right hs.ne').symm)
  let M:=B*C/(2*c^2*μ^2)*2*C
  have M0:0≤M:=by dsimp [M];positivity
  have ub(s:ℝ)(hs:s∈J):|U0 s|≤μ*M*s:=by
    have S:=slope (η s) (en s hs)
    rw [yin s hs,(slope_eq s hs).2.2] at S
    have R0:0<Real.sqrt (1-(U0 s)^2):=by rw [(slope_eq s hs).2.1];exact mul_pos (Wp _ (ee s hs)) S.1
    have R1:Real.sqrt (1-(U0 s)^2)≤1:=by
      calc _≤Real.sqrt 1:=Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
           _=1:=Real.sqrt_one
    rw [abs_div,abs_of_pos (mul_pos hm R0)] at S
    have H:|U0 s|≤M*s*(μ*Real.sqrt (1-(U0 s)^2)):=(div_le_iff₀ (mul_pos hm R0)).mp S.2
    have K:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left R1 hm.le) (mul_nonneg M0 hs.1.le)
    calc |U0 s|≤M*s*(μ*Real.sqrt (1-(U0 s)^2)):=H
         _≤M*s*(μ*1):=K
         _=μ*M*s:=by ring
  have Ulim:Tendsto U0 (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply Metric.tendsto_nhds.2
    intro e e0
    have W:∀ᶠ s in 𝓝[>] (0:ℝ),s∈J:=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds r0).filter_mono nhdsWithin_le_nhds)
    have E:∀ᶠ s in 𝓝[>] (0:ℝ),μ*M*s<e:=
      ((continuous_const.mul continuous_id).continuousAt.tendsto (x:=0)).eventually
        (eventually_lt_nhds (by simpa using e0)) |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [W,E] with s hs h
    rw [Real.dist_eq,sub_zero]
    exact (ub s hs).trans_lt h
  have Xc:=continuous_right_endpoint r0
    (fun s hs=>(xjet s hs).continuousAt.continuousWithinAt) Xlim (by simp [X0])
  have Uc:=continuous_right_endpoint r0
    (fun s hs=>(uj s hs).continuousAt.continuousWithinAt) Ulim (by simp [U0])
  have positive(s:ℝ)(hs:s∈Ico 0 r):0<H (X0 s,s):=by
    rcases eq_or_lt_of_le hs.1 with h|h
    · rw [←h];simp only [X0,ite_eq_left rfl];exact axisPos x₀ x₀mem
    · exact hp s ⟨h,hs.2⟩
  have small(s:ℝ)(hs:s∈Ico 0 r):|U0 s|<1:=by
    rcases eq_or_lt_of_le hs.1 with h|h
    · rw [←h];simp [U0]
    · exact (slope_eq s ⟨h,hs.2⟩).1
  let X:=axisEvenGraph X0
  let U:=axisOddMomentum U0
  have regXU:=reflected_axis_graph_smooth hm.ne' r0 hH even Xc Uc (by simp [U0])
    positive small xjet uj mom
  have Xe(s:ℝ)(hs:0<s):X=ᶠ[𝓝 s] X0:=
    (eventually_gt_nhds hs).mono fun z hz=>by simp [X,axisEvenGraph,abs_of_pos hz]
  have Ue(s:ℝ)(hs:0<s):U=ᶠ[𝓝 s] U0:=
    (eventually_gt_nhds hs).mono fun z hz=>by simp [U,axisOddMomentum,abs_of_pos hz,hz.le]
  have xeven:Function.Even X:=fun s=>by simp [X,axisEvenGraph]
  have uodd:Function.Odd U:=by
    intro s
    rcases lt_trichotomy s 0 with n|z|p
    · simp [U,axisOddMomentum,not_le.mpr n,neg_nonneg.mpr n.le]
    · simp [z,U,axisOddMomentum,U0]
    · simp [U,axisOddMomentum,p.le,not_le.mpr (neg_neg_of_pos p)]
  refine ⟨x₀,r,X,U,η,r0,x₀mem,by simp [X,axisEvenGraph,X0],by simp [U,axisOddMomentum,U0],
    regXU.1,regXU.2,xeven,uodd,ηlim,xlim,?_⟩
  intro s hs
  have xx: X s=X0 s:=(Xe s hs.1).eq_of_nhds
  have uu: U s=U0 s:=(Ue s hs.1).eq_of_nhds
  rw [xx,uu]
  refine ⟨ee s hs,pair s hs,hp s hs,(slope_eq s hs).1,ηjet s hs,?_,?_⟩
  · simpa only [axisGraphJet,xx,uu] using (xjet s hs).congr_of_eventuallyEq (Xe s hs.1)
  · have A:graphMomentum H X U=ᶠ[𝓝 s] graphMomentum H X0 U0:=
      Filter.Eventually.mono ((Xe s hs.1).and (Ue s hs.1)) (fun z h=>by simp only [graphMomentum,h.1,h.2])
    simpa only [axisGraphJet,xx,uu] using (mom s hs).congr_of_eventuallyEq A

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
