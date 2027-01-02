/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripRegular
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxisProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OppositeAxisReflection
import Mathlib.Tactic

/-! Pole regularity of the genuine infinite-strip isometry. The finite
longitudinal limit follows from the vanishing tangential momentum and
quadratic elapsed distance; only then is the signed smooth inverse graph
theorem applied on a finite collar. The opposite pole is the actual
reversed and reflected path. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- The smooth even density factor at the zero polar coordinate. -/
def infinitePoleFactor (A:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  signedSineAxisFactor p.2*A p

private theorem poleFactor_smooth {A:OrbitPlane→ℝ}(hA:ContDiff ℝ ∞ A):
    ContDiff ℝ ∞ (infinitePoleFactor A):=
  (signedSineAxisFactor_smooth.comp contDiff_snd).mul hA

private theorem poleFactor_even {A:OrbitPlane→ℝ}(he:∀x y:ℝ,A (x,-y)=A (x,y)):
    ∀x y:ℝ,infinitePoleFactor A (x,-y)=infinitePoleFactor A (x,y):=by
  intro x y
  simp only [infinitePoleFactor,signedSineAxisFactor_even y,he x y]

/-- A genuine local signed graph and smooth square-root parametrization,
with the longitudinal limit and positive transverse velocity of the
original distance parametrization. The graph uses the actual factor H. -/
structure InfiniteAreaPoleGraph (γ:ℝ→OrbitPlane)(D:ℝ)(H:OrbitPlane→ℝ) where
  x₀ : ℝ
  ε : ℝ
  r : ℝ
  X : ℝ→ℝ
  U : ℝ→ℝ
  η : ℝ→ℝ
  β : ℝ→OrbitPlane
  v : ℝ
  ε_pos : 0<ε
  ε_le : ε≤D
  r_pos : 0<r
  x_lim : Tendsto (fun t=>(γ t).1) (𝓝[>] (0:ℝ)) (𝓝 x₀)
  y_lim : Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0)
  transverse : ∀t∈Ioo 0 ε,0<(deriv γ t).2
  X_zero : X 0=x₀
  U_zero : U 0=0
  X_smooth : ContDiffOn ℝ ∞ X (Ioo (-r) r)
  U_smooth : ContDiffOn ℝ ∞ U (Ioo (-r) r)
  X_even : Function.Even X
  U_odd : Function.Odd U
  η_lim : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0)
  graph : ∀s∈Ioo 0 r, η s∈Ioo 0 ε∧γ (η s)=(X s,s)∧
    0<H (X s,s)∧|U s|<1∧
    HasDerivAt η (s*H (X s,s)/Real.sqrt (1-(U s)^2)) s∧
    HasDerivAt X (graphSlope 1 (axisGraphJet X U s)) s∧
    HasDerivAt (graphMomentum H X U) (s*graphSource 1 H (axisGraphJet X U s)) s
  β_smooth : ContDiffAt ℝ ∞ β 0
  β_zero : β 0=(x₀,0)
  v_pos : 0<v
  β_deriv : HasDerivAt β (0,v) 0
  β_actual : ∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=β t

private theorem cosine_time_polar_limit {c D:ℝ}(hc:0<c)(hD:0<D)
    {y:ℝ→ℝ}(hy:∀t∈Ioo 0 D,y t∈Ioo 0 Real.pi)
    (ht:∀t∈Ioo 0 D,c*(1-Real.cos (y t))≤t):
    Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply Metric.tendsto_nhds.2
  intro e he
  let k:=c*(2/Real.pi^2)
  have k0:0<k:=by dsimp[k];positivity
  have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 D:=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds)
  have small:∀ᶠ t in 𝓝[>] (0:ℝ),t<k*e^2:=
    (eventually_lt_nhds (show 0<k*e^2 by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [win,small] with t hti hts
  have H:=Real.cos_le_one_sub_mul_cos_sq (x:=y t)
    (by rw [abs_of_pos (hy t hti).1];exact (hy t hti).2.le)
  have Q:k*(y t)^2≤t:=by
    have T:=mul_le_mul_of_nonneg_left (show 2/Real.pi^2*(y t)^2≤1-Real.cos (y t) by linarith only [H]) hc.le
    exact (by dsimp[k];rw [mul_assoc];exact T.trans (ht t hti))
  have l:(y t)^2<e^2:=(lt_of_mul_lt_mul_left (Q.trans_lt hts) k0.le)
  rw [Real.dist_eq,sub_zero,abs_of_pos (hy t hti).1]
  exact (sq_lt_sq₀ (hy t hti).1.le he.le).mp l

private theorem one_sub_cos_le_sq_half (y:ℝ)(hy:y∈Icc 0 Real.pi):
    1-Real.cos y≤y^2/2:=by
  have hy2:0≤y/2:=by linarith [hy.1]
  have hs:0≤Real.sin (y/2):=Real.sin_nonneg_of_nonneg_of_le_pi hy2 (by linarith [hy.2,Real.pi_pos])
  have hc:Real.cos y=1-2*Real.sin (y/2)^2:=by
    calc
      _=Real.cos (2*(y/2)):=congrArg Real.cos (by ring)
      _=_:=by rw [Real.cos_two_mul];nlinarith only [Real.sin_sq_add_cos_sq (y/2)]
  have sq:Real.sin (y/2)^2≤(y/2)^2:=
    (sq_le_sq₀ hs hy2).2 (Real.sin_le hy2)
  rw [hc]
  nlinarith only [sq]

/-- North-pole connector for a true smooth unit geodesic. The assumed
lower and upper elapsed-time tests are the existing distance estimates,
not a finite-coordinate or smooth-pole hypothesis. -/
theorem infiniteAreaStrip_regular_pole {c C B D:ℝ}(hc:0<c)(hC:0<C)(hB:0≤B)(hD:0<D)
    (F:Fields)(A:OrbitPlane→ℝ)(As:ContDiff ℝ ∞ A)
    (even:∀x y:ℝ,A (x,-y)=A (x,y))(axisPos:∀x:ℝ,0<A (x,0))
    (hfactor:∀q∈infiniteAreaStrip,completionDensity F q=Real.sin q.2*A q)
    (hlo:∀q∈infiniteAreaStrip,c*Real.sin q.2≤completionDensity F q)
    (hhi:∀q∈infiniteAreaStrip,completionDensity F q≤C*Real.sin q.2)
    (hb:∀q∈(univ:Set ℝ)×ˢIoo 0 Real.pi,
      |orbitD 0 (completionDensity F) q|≤B*completionDensity F q)
    (γ:ℝ→OrbitPlane)(hγ:MapsTo γ (Ioo 0 D) ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (hTime:∀t∈Ioo 0 D,c*(1-Real.cos (γ t).2)≤t∧t≤C*(1-Real.cos (γ t).2))
    (reg:∀t∈Ioo 0 D,ContDiffAt ℝ ∞ γ t)
    (unit:∀t∈Ioo 0 D,areaMetric 1 F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 D,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
        ((1:ℝ)^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        ((1:ℝ)⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t):
    Nonempty (InfiniteAreaPoleGraph γ D (infinitePoleFactor A)):=by
  let H:=infinitePoleFactor A
  let I:=Ioo 0 D
  let x:=fun t:ℝ=>(γ t).1
  let y:=fun t:ℝ=>(γ t).2
  let W:=fun t:ℝ=>completionDensity F (γ t)
  let dx:=fun t:ℝ=>(deriv γ t).1
  let dy:=fun t:ℝ=>(deriv γ t).2
  let P:=axialMomentum 1 F γ
  let dP:=fun t:ℝ=>orbitD 0 H (γ t)/H (γ t)
  let c' := c*(2/Real.pi)
  have c0:0<c':=by dsimp[c'];positivity
  have hH:=poleFactor_smooth As
  have ev:=poleFactor_even even
  have ap(x:ℝ):0<H (x,0):=by simpa [H,infinitePoleFactor] using axisPos x
  let Ω: Set OrbitPlane:=(univ:Set ℝ)×ˢIoo 0 Real.pi
  have hΩ:IsOpen Ω:=isOpen_univ.prod isOpen_Ioo
  have subΩ:Ω⊆infiniteAreaStrip:=fun q hq=>⟨hq.1,Ioo_subset_Icc_self hq.2⟩
  have fact(q:OrbitPlane)(hq:q∈Ω):completionDensity F q=q.2*H q:=by
    rw [hfactor q (subΩ hq),signedSineAxisFactor_identity]
    unfold H infinitePoleFactor
    ring
  have wp(q:OrbitPlane)(hq:q∈Ω):0<completionDensity F q:=
    (mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2)).trans_le (hlo q (subΩ hq))
  have hp(q:OrbitPlane)(hq:q∈Ω):0<H q:=by
    have T:=wp q hq
    rw [fact q hq] at T
    exact pos_of_mul_pos_right T hq.2.1.le
  have pos(q:OrbitPlane)(hq:q∈Ω):0<F.axial q:=
    pos_of_mul_pos_left (wp q hq) (Real.exp_pos _).le
  have fac(q:OrbitPlane)(hq:q∈Ω):
      F.k=ᶠ[𝓝 q] fun z=>Real.log z.2+Real.log (H z):=by
    filter_upwards [hΩ.mem_nhds hq] with z hz
    have E:Real.log (completionDensity F z)=F.k z:=by
      rw [completionDensity,Real.log_mul (pos z hz).ne' (Real.exp_pos _).ne',Real.log_exp]
      change _=F.conformal z+Real.log (F.axial z)
      ring
    rw [←E,fact z hz,Real.log_mul hz.2.1.ne' (hp z hz).ne']
  have dW(q:OrbitPlane)(hq:q∈Ω):orbitD 0 (completionDensity F) q=q.2*orbitD 0 H q:=by
    have eq:(completionDensity F)=ᶠ[𝓝 q] fun z=>z.2*H z:=
      Filter.Eventually.mono (show ∀ᶠ z in 𝓝 q,z∈Ω from hΩ.mem_nhds hq) fun z hz=>fact z hz
    change directional (planarBasis 0) (completionDensity F) q=_
    rw [directional_congr _ eq,directional_mul_real _ differentiableAt_snd
      (hH.differentiable (by simp) q)]
    have d0:directional (planarBasis 0) (fun z:OrbitPlane=>z.2) q=0:=by
      unfold directional
      change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) q (planarBasis 0)=0
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [d0,zero_mul,zero_add]
    rfl
  have hbound(q:OrbitPlane)(hq:q∈Ω):|orbitD 0 H q/H q|≤B:=by
    have T:=hb q hq
    rw [dW q hq,fact q hq,abs_mul,abs_of_pos hq.2.1] at T
    rw [abs_div,abs_of_pos (hp q hq)]
    exact (div_le_iff₀ (hp q hq)).2 (by
      apply le_of_mul_le_mul_left _ hq.2.1
      convert T using 1; ring)
  have limY:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0):=
    cosine_time_polar_limit hc hD (fun t ht=>(hγ ht).2) (fun t ht=>(hTime t ht).1)
  have near:=limY.eventually (eventually_lt_nhds (show 0<Real.pi/2 by positivity))
  obtain ⟨O,hO,hnear⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  obtain ⟨ρ,hρ,hball⟩:=Metric.mem_nhds_iff.mp hO
  let δ:=min D ρ
  have δ0:0<δ:=lt_min hD hρ
  have sub:Ioo 0 δ⊆I:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have half(t:ℝ)(ht:t∈Ioo 0 δ):y t<Real.pi/2:=by
    have htB:t∈ball (0:ℝ) ρ:=by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_right _ _)
    exact hnear ⟨hball htB,ht.1⟩
  have xd(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt x (dx t) t:=((reg t (sub ht)).differentiableAt (by simp)).hasDerivAt.fst
  have yd(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt y (dy t) t:=((reg t (sub ht)).differentiableAt (by simp)).hasDerivAt.snd
  have ydc:ContinuousOn dy (Ioo 0 δ):=fun t ht=>(((reg t (sub ht)).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))).snd.continuousWithinAt
  have py(t:ℝ)(ht:t∈Ioo 0 δ):0<y t:=(hγ (sub ht)).2.1
  have distUpper(t:ℝ)(ht:t∈Ioo 0 δ):t≤C*(y t)^2/2:=by
    have T:=(hTime t (sub ht)).2
    have E:=one_sub_cos_le_sq_half (y t) (Ioo_subset_Icc_self (hγ (sub ht)).2)
    exact T.trans (by have :=mul_le_mul_of_nonneg_left E hC.le;linarith)
  have Wlo(t:ℝ)(ht:t∈Ioo 0 δ):c'*y t≤W t:=by
    have T:=Real.mul_le_sin (py t ht).le (half t ht).le
    exact (by dsimp[c'];rw [mul_assoc];exact (mul_le_mul_of_nonneg_left T hc.le).trans (hlo _ (subΩ (hγ (sub ht)))))
  have Whi(t:ℝ)(ht:t∈Ioo 0 δ):W t≤C*y t:=
    (hhi _ (subΩ (hγ (sub ht)))).trans (mul_le_mul_of_nonneg_left (Real.sin_le (py t ht).le) hC.le)
  have un(t:ℝ)(ht:t∈Ioo 0 δ):W t^2*((1:ℝ)^2*(dx t)^2+(dy t)^2)=1:=by
    rw [show W t^2=areaScale F (γ t) from completionDensity_sq F (pos _ (hγ (sub ht)))]
    have E:=unit t (sub ht)
    change areaScale F (γ t)*((1:ℝ)^2*(deriv γ t).1*(deriv γ t).1+(deriv γ t).2*(deriv γ t).2)=1 at E
    simpa only [dx,dy,pow_two,mul_assoc] using E
  have Pval(t:ℝ)(ht:t∈Ioo 0 δ):P t=(W t)^2*(1:ℝ)^2*dx t:=by
    rw [show W t^2=areaScale F (γ t) from completionDensity_sq F (pos _ (hγ (sub ht)))]
    rfl
  have Ps(t:ℝ)(ht:t∈Ioo 0 δ):|P t|≤1*W t:=axialMomentum_bound zero_lt_one (pos _ (hγ (sub ht))) (unit t (sub ht))
  have Pd(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt P (dP t) t:=by
    have q:=hγ (sub ht)
    have kd:DifferentiableAt ℝ F.k (γ t):=
      (((contDiffAt_snd.log q.2.1.ne').add
        (hH.contDiffAt.log (hp _ q).ne')).differentiableAt (by simp)).congr_of_eventuallyEq (fac _ q)
    rw [show dP t=orbitD 0 F.k (γ t) from (axialMomentum_rate_factor
      (hH.differentiable (by simp) _) (hp _ q) q.2.1 (fac _ q)).symm]
    exact axialMomentum_derivative one_ne_zero ((reg t (sub ht)).differentiableAt (by simp)) kd
      (unit t (sub ht)) (acc t (sub ht))
  obtain ⟨x₀,ε,e0,εδ,xlim,slope⟩:=collapsed_endpoint_graph_control zero_lt_one c0 hC hB δ0
    xd yd ydc py limY distUpper Wlo Whi un Pval Ps Pd (fun t ht=>hbound _ (hγ (sub ht)))
  have xnear:=xlim.eventually (ball_mem_nhds x₀ (show (0:ℝ)<1 by norm_num))
  obtain ⟨O',hO',hxnear⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp xnear
  obtain ⟨ρ',hρ',hball'⟩:=Metric.mem_nhds_iff.mp hO'
  let d:=min ε ρ'
  have d0:0<d:=lt_min e0 hρ'
  have de:d≤ε:=min_le_left _ _
  have dd:d≤δ:=de.trans εδ
  have ds:Ioo 0 d⊆Ioo 0 δ:=fun t ht=>⟨ht.1,ht.2.trans_le dd⟩
  have inside(t:ℝ)(ht:t∈Ioo 0 d):(γ t).1∈Icc (x₀-1) (x₀+1)∧0<(γ t).2:=by
    have htB:t∈ball (0:ℝ) ρ':=by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_right _ _)
    have L:x t∈ball x₀ 1:=hxnear ⟨hball' htB,ht.1⟩
    rw [mem_ball,Real.dist_eq,abs_lt] at L
    exact ⟨⟨by dsimp[x] at L;linarith [L.1],by dsimp[x] at L;linarith [L.2]⟩,py t (ds ht)⟩
  obtain ⟨x1,r,X,U,η,r0,_,X0,U0,Xs,Us,Xe,Uo,ηlim,x1lim,jet⟩:=
    actual_axis_graph zero_lt_one d0 c0 hC hB hH ev (fun x _=>ap x)
      (fun t ht=>reg t (sub (ds ht))) inside limY
      (fun t ht=>pos _ (hγ (sub (ds ht)))) (fun t ht=>fac _ (hγ (sub (ds ht))))
      (fun t ht=>fact _ (hγ (sub (ds ht)))) (fun t ht=>Wlo t (ds ht))
      (fun t ht=>Whi t (ds ht)) (fun t ht=>distUpper t (ds ht))
      (fun t ht=>hbound _ (hγ (sub (ds ht)))) (fun t ht=>unit t (sub (ds ht)))
      (fun t ht=>acc t (sub (ds ht)))
  have H0:0<H (X 0,0):=ap _
  obtain ⟨K,Ks,_,K0,s,s0,sr,hK⟩:=axis_distance_squared_factor r0 hH ev Xs Us Xe Uo U0 H0 ηlim
    (fun t ht=>(jet t ht).2.2.2.2.1)
  have Kp:0<K 0:=by rw [K0];positivity
  obtain ⟨β,βs,β0,βd,βact⟩:=signed_square_root_meridian s0 Ks.contDiffAt
    Kp (Xs.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)) Xe hK
    (fun t ht=>(jet t ⟨ht.1,ht.2.trans sr⟩).2.1)
  exact ⟨⟨x1,d,r,X,U,η,β,(Real.sqrt (K 0))⁻¹,d0,dd.trans (min_le_left _ _),
    r0,x1lim,limY,(fun t ht=>(slope t ⟨ht.1,ht.2.trans_le de⟩).1),
    X0,U0,Xs,Us,Xe,Uo,ηlim,jet,βs,(by rw [β0,X0]),inv_pos.mpr (Real.sqrt_pos.2 Kp),βd,βact⟩⟩

/-- Both genuine collapsed pole graphs of the original infinite-strip
isometry. The second graph uses the literal reversed distance parameter
and reflected angular coordinate, not an independently chosen curve. -/
theorem infiniteAreaStrip_isometric_pole_graphs {c C B D:ℝ}
    (hc:0<c)(hC:0<C)(hB:0≤B)(hD:0<D)
    (F:Fields)(A:OrbitPlane→ℝ)(As:ContDiff ℝ ∞ A)
    (even0:∀x y:ℝ,A (x,-y)=A (x,y))
    (evenπ:∀x y:ℝ,A (x,Real.pi-y)=A (x,Real.pi+y))
    (axisPos:∀x:ℝ,0<A (x,0)∧0<A (x,Real.pi))
    (hfactor:∀q∈infiniteAreaStrip,completionDensity F q=Real.sin q.2*A q)
    (hF:ContinuousOn (completionDensity F) infiniteAreaStrip)
    (hlo:∀q∈infiniteAreaStrip,c*Real.sin q.2≤completionDensity F q)
    (hhi:∀q∈infiniteAreaStrip,completionDensity F q≤C*Real.sin q.2)
    (hb:∀q∈(univ:Set ℝ)×ˢIoo 0 Real.pi,
      |orbitD 0 (completionDensity F) q|≤B*completionDensity F q)
    (hk:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (γ:ℝ→OrbitPlane)(hγ:MapsTo γ (Ioo 0 D) ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (isom:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
      finiteAreaDistance 1 F infiniteAreaStrip (γ s) (γ t)=|s-t|)
    (hTime:∀t∈Ioo 0 D,c*(1-Real.cos (γ t).2)≤t∧t≤C*(1-Real.cos (γ t).2)∧
      c*(1+Real.cos (γ t).2)≤D-t∧D-t≤C*(1+Real.cos (γ t).2)):
    Nonempty (InfiniteAreaPoleGraph γ D (infinitePoleFactor A)) ∧
      Nonempty (InfiniteAreaPoleGraph (fun t=>verticalReflect Real.pi (γ (D-t))) D
        (infinitePoleFactor (A∘verticalReflect Real.pi))) :=by
  have H(t:ℝ)(ht:t∈Ioo 0 D):=infiniteAreaStrip_isometric_regular hc F hF hlo hk γ hγ isom ht
  have reg(t:ℝ)(ht:t∈Ioo 0 D):ContDiffAt ℝ ∞ γ t:=(H t ht).1
  have unit(t:ℝ)(ht:t∈Ioo 0 D):areaMetric 1 F (γ t) (deriv γ t) (deriv γ t)=1:=(H t ht).2.1
  refine ⟨infiniteAreaStrip_regular_pole hc hC hB hD F A As even0
    (fun x=>(axisPos x).1) hfactor hlo hhi hb γ hγ
    (fun t ht=>⟨(hTime t ht).1,(hTime t ht).2.1⟩) reg unit (fun t ht=>(H t ht).2.2),?_⟩
  let J:=verticalReflect Real.pi
  let A':=A∘J
  let F':=reflectedAreaFields Real.pi F
  let γ':=fun t=>J (γ (D-t))
  let Ω:Set OrbitPlane:=(univ:Set ℝ)×ˢIoo 0 Real.pi
  have hΩ:IsOpen Ω:=isOpen_univ.prod isOpen_Ioo
  have subΩ:Ω⊆infiniteAreaStrip:=fun q hq=>⟨hq.1,Ioo_subset_Icc_self hq.2⟩
  have Jmem(q:OrbitPlane)(hq:q∈infiniteAreaStrip):J q∈infiniteAreaStrip:=by
    exact ⟨mem_univ _,⟨by change 0≤Real.pi-q.2;linarith [hq.2.2],
      by change Real.pi-q.2≤Real.pi;linarith [hq.2.1]⟩⟩
  have Jint(q:OrbitPlane)(hq:q∈Ω):J q∈Ω:=by
    exact ⟨mem_univ _,⟨by change 0<Real.pi-q.2;linarith [hq.2.2],
      by change Real.pi-q.2<Real.pi;linarith [hq.2.1]⟩⟩
  have A's:ContDiff ℝ ∞ A':=As.comp (verticalReflect_smooth _)
  have ev(x y:ℝ):A' (x,-y)=A' (x,y):=by
    change A (x,Real.pi- -y)=A (x,Real.pi-y)
    rw [sub_neg_eq_add,evenπ]
  have ap(x:ℝ):0<A' (x,0):=by
    change 0<A (x,Real.pi-0)
    rw [sub_zero]
    exact (axisPos x).2
  have f'(q:OrbitPlane)(hq:q∈infiniteAreaStrip):
      completionDensity F' q=Real.sin q.2*A' q:=by
    change completionDensity F (J q)=Real.sin q.2*A (J q)
    rw [hfactor _ (Jmem q hq)]
    change Real.sin (Real.pi-q.2)*A (J q)=_
    rw [Real.sin_pi_sub]
  have lo'(q:OrbitPlane)(hq:q∈infiniteAreaStrip):
      c*Real.sin q.2≤completionDensity F' q:=by
    have T:=hlo _ (Jmem q hq)
    change c*Real.sin (Real.pi-q.2)≤completionDensity F (J q) at T
    rw [Real.sin_pi_sub] at T
    exact T
  have hi'(q:OrbitPlane)(hq:q∈infiniteAreaStrip):
      completionDensity F' q≤C*Real.sin q.2:=by
    have T:=hhi _ (Jmem q hq)
    change completionDensity F (J q)≤C*Real.sin (Real.pi-q.2) at T
    rw [Real.sin_pi_sub] at T
    exact T
  have db(q:OrbitPlane)(hq:q∈Ω):DifferentiableAt ℝ (completionDensity F) q:=by
    have eq:(completionDensity F)=ᶠ[𝓝 q] fun z=>Real.sin z.2*A z:=
      Filter.Eventually.mono (show ∀ᶠ z in 𝓝 q,z∈Ω from hΩ.mem_nhds hq)
        (fun z hz=>hfactor z (subΩ hz))
    exact ((Real.contDiff_sin.comp contDiff_snd).mul As).differentiable (by simp) q
      |>.congr_of_eventuallyEq eq
  have b'(q:OrbitPlane)(hq:q∈Ω):
      |orbitD 0 (completionDensity F') q|≤B*completionDensity F' q:=by
    have v:=reflected_directional Real.pi (db (J q) (Jint q hq)) (planarBasis 0)
    rw [show verticalReflect Real.pi (J q)=q from verticalReflect_involutive _ q] at v
    have E:verticalReflectLinear (planarBasis 0)=planarBasis 0:=by
      rw [verticalReflectLinear_apply];apply Prod.ext
      · rfl
      · change -(0:ℝ)=0;exact neg_zero
    rw [E] at v
    change orbitD 0 (completionDensity F') q=orbitD 0 (completionDensity F) (J q) at v
    rw [v]
    exact hb _ (Jint q hq)
  have revmem(t:ℝ)(ht:t∈Ioo 0 D):D-t∈Ioo 0 D:=⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have g':MapsTo γ' (Ioo 0 D) Ω:=fun t ht=>Jint _ (hγ (revmem t ht))
  have time'(t:ℝ)(ht:t∈Ioo 0 D):
      c*(1-Real.cos (γ' t).2)≤t∧t≤C*(1-Real.cos (γ' t).2):=by
    have T:=(hTime (D-t) (revmem t ht)).2.2
    change c*(1-Real.cos (Real.pi-(γ (D-t)).2))≤t∧
      t≤C*(1-Real.cos (Real.pi-(γ (D-t)).2))
    rw [Real.cos_pi_sub]
    constructor <;> linarith [T.1,T.2]
  have ref:=reversed_reflected_geodesic (c:=Real.pi) reg
    (fun t ht=>(hk.contDiffAt (hΩ.mem_nhds (hγ ht))).differentiableAt (by simp))
    unit (fun t ht=>(H t ht).2.2)
  exact infiniteAreaStrip_regular_pole hc hC hB hD F' A' A's ev ap f' lo' hi' b'
    γ' g' time' (fun t ht=>(ref t ht).1) (fun t ht=>(ref t ht).2.2.1)
    (fun t ht=>(ref t ht).2.2.2)

/-- The smooth actual square-root germ at the opposite pole in the
original angular coordinate, with negative transverse derivative. -/
theorem InfiniteAreaPoleGraph.opposite_axis_square_root {γ:ℝ→OrbitPlane}{D:ℝ}
    {H:OrbitPlane→ℝ}
    (G:InfiniteAreaPoleGraph (fun t=>verticalReflect Real.pi (γ (D-t))) D H):
    ∃β:ℝ→OrbitPlane,ContDiffAt ℝ ∞ β 0∧β 0=(G.x₀,Real.pi)∧
      HasDerivAt β (0,-G.v) 0∧(∀ᶠ t in 𝓝[>] (0:ℝ),γ (D-t^2)=β t):=by
  let β:=verticalReflect Real.pi∘G.β
  have bs:ContDiffAt ℝ ∞ β 0:=
    (verticalReflect_smooth _).contDiffAt.comp 0 G.β_smooth
  have bz:β 0=(G.x₀,Real.pi):=by
    change verticalReflect Real.pi (G.β 0)=_
    rw [G.β_zero];simp [verticalReflect]
  have bd:HasDerivAt β (0,-G.v) 0:=by
    have T:=(verticalReflect_deriv Real.pi (G.β 0)).comp_hasDerivAt 0 G.β_deriv
    simpa only [verticalReflectLinear_apply] using T
  refine ⟨β,bs,bz,bd,?_⟩
  filter_upwards [G.β_actual] with t ht
  change verticalReflect Real.pi (γ (D-t^2))=G.β t at ht
  change γ (D-t^2)=verticalReflect Real.pi (G.β t)
  rw [←ht,verticalReflect_involutive]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
end
