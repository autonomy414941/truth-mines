/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripSmoothMeridian
public import TruthMines.Core.Geometry.ConstantRank.InverseFunction
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripSmoothMeridian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPoleGraph
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalSmoothMeridian
import Mathlib.Tactic

/-! Genuine smoothness on a common open parameter neighborhood for
the minimizing meridian. In contrast to smoothness at each point of
a closed interval, this uses the actual signed inverse graph with a
smooth local inverse on an open domain. The exterior branches are
the genuine signed pole germs. All old closed-interval identities
are retained by actual equality and derivative uniqueness there. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- The actual distance-square factor has a genuine smooth signed
inverse on an open interval, not just a smooth germ at one point. -/
theorem signed_square_root_meridian_open {r:ℝ}(r0:0<r)
    {A X η:ℝ→ℝ}{γ:ℝ→OrbitPlane}(As:ContDiff ℝ ∞ A)(A0:0<A 0)
    (Xs:ContDiffOn ℝ ∞ X (Ioo (-r) r))(evenX:Function.Even X)
    (factor:∀s∈Ioo 0 r,η s=s^2*A s)
    (actual:∀s∈Ioo 0 r,γ (η s)=(X s,s)):
    ∃ε>0,∃β:ℝ→OrbitPlane,ContDiffOn ℝ ∞ β (Ioo (-ε) ε)∧
      β 0=(X 0,0)∧HasDerivAt β (0,(Real.sqrt (A 0))⁻¹) 0∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=β t):=by
  let h:=fun s:ℝ=>s*Real.sqrt (A s)
  let w:=Real.sqrt (A 0)
  have w0:0<w:=Real.sqrt_pos.2 A0
  have h0:h 0=0:=by simp [h]
  have hp:∀ᶠ s in 𝓝 (0:ℝ),0<A s:=
    As.continuous.continuousAt.eventually (eventually_gt_nhds A0)
  have hs:∀ᶠ s in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ h s:=
    hp.mono fun s hs=>contDiffAt_id.mul (As.contDiffAt.sqrt hs.ne')
  have dh:HasDerivAt h w 0:=by
    have E:=((hasDerivAt_id (0:ℝ)).mul (((As.contDiffAt.sqrt A0.ne').differentiableAt (by simp)).hasDerivAt))
    change HasDerivAt (id * fun s=>Real.sqrt (A s)) w 0
    convert E using 1
    simp [w]
  let d:=dh.hasFDerivAt_equiv w0.ne'
  have inv:(fderiv ℝ h 0).IsInvertible:=by
    rw [d.fderiv]
    exact ⟨_,rfl⟩
  obtain ⟨Φ,hΦ,Φeq,_,Φsym⟩:=
    TruthMines.Core.Geometry.ConstantRank.exists_openPartialHomeomorph_contDiffOn
      (n:=∞) (by simp) hs inv
  let z:=Φ.symm
  have Φ0:Φ 0=0:=(Φeq 0 hΦ).trans h0
  have zmem:(0:ℝ)∈Φ.target:=by rw [←Φ0];exact Φ.map_source hΦ
  have z0:z 0=0:=by
    change Φ.symm 0=0
    calc Φ.symm 0=Φ.symm (Φ 0):=congrArg Φ.symm Φ0.symm
         _=0:=Φ.left_inv hΦ
  have zs:ContDiffAt ℝ ∞ z 0:=Φsym.contDiffAt (Φ.open_target.mem_nhds zmem)
  have L:z∘h=ᶠ[𝓝 (0:ℝ)] id:=by
    filter_upwards [Φ.open_source.mem_nhds hΦ] with s hs'
    change Φ.symm (h s)=s
    rw [←Φeq s hs',Φ.left_inv hs']
  have zd:HasDerivAt z w⁻¹ 0:=by
    have D:HasDerivAt z (deriv z 0) 0:=(zs.differentiableAt (by simp)).hasDerivAt
    have C:=D.comp_of_eq 0 dh h0.symm
    have I:HasDerivAt id (deriv z 0*w) 0:=C.congr_of_eventuallyEq L.symm
    have E:deriv z 0*w=1:=I.unique (hasDerivAt_id 0)
    have R:deriv z 0=1/w:=(eq_div_iff w0.ne').mpr E
    simpa only [R,one_div] using D
  have X0:ContDiffAt ℝ ∞ X 0:=
    Xs.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)
  have dx:HasDerivAt X (deriv X 0) 0:=(X0.differentiableAt (by simp)).hasDerivAt
  have DX:deriv X 0=0:=by
    have Q:HasDerivAt (fun t:ℝ=>-t) (-1) 0:=by
      change HasDerivAt (-id) (-1) 0
      exact (hasDerivAt_id (0:ℝ)).neg
    have H:=dx.comp_of_eq 0 Q (by simp)
    change HasDerivAt (fun t=>X (-t)) (deriv X 0*(-1)) 0 at H
    rw [show (fun t=>X (-t))=X from funext evenX] at H
    linarith only [H.unique dx]
  let β:=fun t:ℝ=>(X (z t),z t)
  have win:∀ᶠ t in 𝓝 (0:ℝ),z t∈Ioo (-r) r:=
    zs.continuousAt.tendsto.eventually (by rw [z0];exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)
  have pos:∀ᶠ t in 𝓝 (0:ℝ),0<A (z t):=
    (As.continuous.continuousAt.comp zs.continuousAt).eventually
      (eventually_gt_nhds (by change 0<A (z 0);rw [z0];exact A0))
  obtain ⟨ε,ε0,εball⟩:=Metric.mem_nhds_iff.mp (inter_mem (Φ.open_target.mem_nhds zmem) (win.and pos))
  have admiss(t:ℝ)(ht:t∈Ioo (-ε) ε):
      t∈Φ.target ∧ z t∈Ioo (-r) r ∧ 0<A (z t):=
    εball (by rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ht)
  have βs:ContDiffOn ℝ ∞ β (Ioo (-ε) ε):=by
    intro t ht
    obtain ⟨hT,hz,hA⟩:=admiss t ht
    have Z:ContDiffAt ℝ ∞ z t:=Φsym.contDiffAt (Φ.open_target.mem_nhds hT)
    exact (((Xs.contDiffAt (isOpen_Ioo.mem_nhds hz)).comp t Z).prodMk Z).contDiffWithinAt
  have β0:β 0=(X 0,0):=by simp [β,z0]
  have βd:HasDerivAt β (0,w⁻¹) 0:=by
    have T:HasDerivAt (X∘z) 0 0:=by simpa only [DX,zero_mul] using dx.comp_of_eq 0 zd z0.symm
    exact T.prodMk zd
  refine ⟨ε,ε0,β,βs,β0,βd,?_⟩
  have near:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (-ε) ε:=
    (show ∀ᶠ t in 𝓝 (0:ℝ),t∈Ioo (-ε) ε from
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr ε0,ε0⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [near,self_mem_nhdsWithin] with t ht t0
  obtain ⟨hT,hz,hA⟩:=admiss t ht
  have hr:h (z t)=t:=by
    rw [←Φeq _ (Φ.map_target hT)]
    exact Φ.right_inv hT
  have zpos:0<z t:=by
    have E:0<z t*Real.sqrt (A (z t)):=by change 0<h (z t);rw [hr];exact t0
    exact pos_of_mul_pos_left E (Real.sqrt_nonneg _)
  have e:η (z t)=t^2:=by
    calc
      _=z t^2*A (z t):=factor _ ⟨zpos,hz.2⟩
      _=(h (z t))^2:=by dsimp [h];rw [mul_pow,Real.sq_sqrt hA.le]
      _=t^2:=congrArg (fun a:ℝ=>a^2) hr
  rw [←e,actual _ ⟨zpos,hz.2⟩]

/-- A previously verified actual pole graph supplies a smooth
square-root branch on a genuine signed open interval. -/
theorem InfiniteAreaPoleGraph.square_root_open {γ:ℝ→OrbitPlane}{D:ℝ}{H:OrbitPlane→ℝ}
    (G:InfiniteAreaPoleGraph γ D H)
    (hs:ContDiff ℝ ∞ H)(he:∀x y:ℝ,H (x,-y)=H (x,y))(hp:0<H (G.x₀,0)):
    ∃ε>0,∃(β:ℝ→OrbitPlane)(a:ℝ),0<a∧
      ContDiffOn ℝ ∞ β (Ioo (-ε) ε)∧β 0=(G.x₀,0)∧
      HasDerivAt β (0,a) 0∧(∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=β t):=by
  have h0:0<H (G.X 0,0):=by rw [G.X_zero];exact hp
  obtain ⟨A,As,_,A0,r,r0,hr,fac⟩:=axis_distance_squared_factor G.r_pos hs he
    G.X_smooth G.U_smooth G.X_even G.U_odd G.U_zero h0 G.η_lim
    (fun s ht=>(G.graph s ht).2.2.2.2.1)
  have ap:0<A 0:=by rw [A0];positivity
  obtain ⟨ε,ε0,β,bs,b0,bd,ba⟩:=signed_square_root_meridian_open r0 As ap
    (G.X_smooth.mono (fun s (ht:s∈Ioo (-r) r)=>⟨(neg_le_neg hr.le).trans_lt ht.1,ht.2.trans hr⟩))
    G.X_even fac (fun s ht=>(G.graph s ⟨ht.1,ht.2.trans hr⟩).2.1)
  exact ⟨ε,ε0,β,_,inv_pos.mpr (Real.sqrt_pos.2 ap),bs,by rw [b0,G.X_zero],bd,ba⟩

/-- The same open square-root germ in the original, not reflected,
coordinates of the opposite pole. -/
theorem InfiniteAreaPoleGraph.opposite_square_root_open {γ:ℝ→OrbitPlane}{D:ℝ}{H:OrbitPlane→ℝ}
    (G:InfiniteAreaPoleGraph (fun t=>verticalReflect Real.pi (γ (D-t))) D H)
    (hs:ContDiff ℝ ∞ H)(he:∀x y:ℝ,H (x,-y)=H (x,y))(hp:0<H (G.x₀,0)):
    ∃ε>0,∃(β:ℝ→OrbitPlane)(a:ℝ),0<a∧
      ContDiffOn ℝ ∞ β (Ioo (-ε) ε)∧β 0=(G.x₀,Real.pi)∧
      HasDerivAt β (0,-a) 0∧(∀ᶠ t in 𝓝[>] (0:ℝ),γ (D-t^2)=β t):=by
  obtain ⟨ε,ε0,b,a,ha,bs,b0,bd,ba⟩:=G.square_root_open hs he hp
  let β:=verticalReflect Real.pi∘b
  have Bs:ContDiffOn ℝ ∞ β (Ioo (-ε) ε):=
    (verticalReflect_smooth _).comp_contDiffOn bs
  have B0:β 0=(G.x₀,Real.pi):=by
    change verticalReflect Real.pi (b 0)=_
    rw [b0];simp [verticalReflect]
  have Bd:HasDerivAt β (0,-a) 0:=by
    simpa only [verticalReflectLinear_apply] using
      ((verticalReflect_deriv Real.pi (b 0)).comp_hasDerivAt 0 bd)
  refine ⟨ε,ε0,β,a,ha,Bs,B0,Bd,?_⟩
  filter_upwards [ba] with t ht
  change verticalReflect Real.pi (γ (D-t^2))=b t at ht
  change γ (D-t^2)=verticalReflect Real.pi (b t)
  rw [←ht,verticalReflect_involutive]

/-- The closed regular meridian has a genuine common smooth open
parameter neighborhood when its two actual square-root branches
have signed open smoothness. The old closed witness is not changed
at any point or derivative of the closed interval. -/
theorem smooth_area_meridian_open {μ L r₀ r₁:ℝ}(L0:0<L)(r0:0<r₀)(r1:0<r₁)
    {F:Fields}{γ B₀ B₁:ℝ→OrbitPlane}{x₀ x₁ u₀ u₁:ℝ}(u0:0<u₀)(u1:0<u₁)
    (B0s:ContDiffOn ℝ ∞ B₀ (Ioo (-r₀) r₀))(B1s:ContDiffOn ℝ ∞ B₁ (Ioo (-r₁) r₁))
    (B0:B₀ 0=(x₀,0))(B1:B₁ 0=(x₁,Real.pi))
    (dB0:HasDerivAt B₀ (0,u₀) 0)(dB1:HasDerivAt B₁ (0,-u₁) 0)
    (first:B₀=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (t^2))
    (last:B₁=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (L-t^2))
    (regular:∀s∈Ioo 0 L,ContDiffAt ℝ ∞ γ s)
    (unit:∀s∈Ioo 0 L,areaMetric μ F (γ s) (deriv γ s) (deriv γ s)=1)
    (pos:∀s∈Ioo 0 L,0<F.axial (γ s))
    (axis:F.axial (x₀,0)=0∧F.axial (x₁,Real.pi)=0)
    {a b:ℝ}(x0:x₀∈Ioo a b)(x1:x₁∈Ioo a b)
    (image:MapsTo γ (Ioo 0 L) (Ioo a b×ˢIoo 0 Real.pi)):
    ∃ε>0,∃β:ℝ→OrbitPlane,ContDiffOn ℝ ∞ β (Ioo (-ε) (1+ε))∧
      (∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t)∧
      β 0=(x₀,0)∧β 1=(x₁,Real.pi)∧
      MapsTo β (Icc 0 1) (Ioo a b×ˢIcc 0 Real.pi)∧
      MapsTo β (Ioo 0 1) (Ioo a b×ˢIoo 0 Real.pi)∧
      (∀t∈Icc 0 1,deriv β t≠0)∧
      (deriv β 0).1=0∧0<(deriv β 0).2∧(deriv β 1).1=0∧0<(deriv β 1).2∧
      (∀s∈Ioo 0 L,∃t∈Ioo 0 1,β t=γ s)∧
      (∀t∈Ioo 0 1,β t=γ ((Real.sqrt L*Real.sin ((Real.pi/2)*t))^2))∧
      (∫t in (0:ℝ)..1,areaSpeed μ F (β t) (deriv β t))=L:=by
  have S0:ContDiffAt ℝ ∞ B₀ 0:=B0s.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)
  have S1:ContDiffAt ℝ ∞ B₁ 0:=B1s.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r1,r1⟩)
  obtain ⟨α,αs,α0,α1,αclosed,αinner,αnz,αd0,αp0,αd1,αp1,αcover,αrep,αlength⟩:=
    smooth_area_meridian L0 u0 u1 S0 S1 B0 B1 dB0 dB1 first last regular unit pos axis x0 x1 image
  let c:=Real.pi/2
  let h₀:=fun t:ℝ=>Real.sqrt L*Real.sin (c*t)
  let h₁:=fun t:ℝ=>Real.sqrt L*Real.cos (c*t)
  let g:=fun t:ℝ=>(h₀ t)^2
  have c0:0<c:=half_pos Real.pi_pos
  have root:0<Real.sqrt L:=Real.sqrt_pos.2 L0
  have h₀s:ContDiff ℝ ∞ h₀:=contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have h₁s:ContDiff ℝ ∞ h₁:=contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have h₀0:h₀ 0=0:=by simp [h₀]
  have h₁1:h₁ 1=0:=by simp [h₁,c,Real.cos_pi_div_two]
  have G(t:ℝ):L-g t=(h₁ t)^2:=by
    dsimp [g,h₀,h₁]
    simp only [mul_pow,Real.sq_sqrt L0.le]
    have E:=congrArg (fun z:ℝ=>L*z) (Real.sin_sq_add_cos_sq (c*t))
    nlinarith only [E]
  have h₀pos(t:ℝ)(ht:t∈Ioo 0 1):0<h₀ t:=
    mul_pos root (Real.sin_pos_of_pos_of_lt_pi (mul_pos c0 ht.1) (by
      have H:=mul_lt_mul_of_pos_left ht.2 c0;dsimp [c] at *;linarith only [H,Real.pi_pos]))
  have h₁pos(t:ℝ)(ht:t∈Ioo 0 1):0<h₁ t:=
    mul_pos root (Real.cos_pos_of_mem_Ioo ⟨by
      have H:=mul_pos c0 ht.1;dsimp [c] at *;linarith only [H,Real.pi_pos],by
      have H:=mul_lt_mul_of_pos_left ht.2 c0;dsimp [c] at *;simpa using H⟩)
  have win0:∀ᶠ t in 𝓝 (0:ℝ),h₀ t∈Ioo (-r₀) r₀:=
    h₀s.continuous.continuousAt.tendsto.eventually (by rw [h₀0];exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)
  have win1:∀ᶠ t in 𝓝 (1:ℝ),h₁ t∈Ioo (-r₁) r₁:=
    h₁s.continuous.continuousAt.tendsto.eventually (by rw [h₁1];exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r1,r1⟩)
  obtain ⟨e₀,e0,E₀⟩:=right_event_interval first
  obtain ⟨e₁,e1,E₁⟩:=right_event_interval last
  have near0:∀ᶠ t in 𝓝 (0:ℝ),h₀ t<e₀:=
    h₀s.continuous.continuousAt.tendsto.eventually (by rw [h₀0];exact eventually_lt_nhds e0)
  have near1:∀ᶠ t in 𝓝 (1:ℝ),h₁ t<e₁:=
    h₁s.continuous.continuousAt.tendsto.eventually (by rw [h₁1];exact eventually_lt_nhds e1)
  let β:=fun t:ℝ=>if t<0 then B₀ (h₀ t) else if 1<t then B₁ (h₁ t) else α t
  have same:EqOn β α (Icc 0 1):=fun t ht=>by simp [β,not_lt.mpr ht.1,not_lt.mpr ht.2]
  have b0:β=ᶠ[𝓝 (0:ℝ)] fun t=>B₀ (h₀ t):=by
    filter_upwards [near0,eventually_lt_nhds zero_lt_one] with t ht hn
    rcases lt_trichotomy t 0 with h|h|h
    · simp [β,h]
    · subst t
      rw [same ⟨le_rfl,zero_le_one⟩,α0,h₀0,B0]
    · rw [same ⟨h.le,hn.le⟩,αrep t ⟨h,hn⟩]
      exact (E₀ _ ⟨h₀pos t ⟨h,hn⟩,ht⟩).symm
  have b1:β=ᶠ[𝓝 (1:ℝ)] fun t=>B₁ (h₁ t):=by
    filter_upwards [near1,eventually_gt_nhds zero_lt_one] with t ht hn
    rcases lt_trichotomy t 1 with h|h|h
    · rw [same ⟨hn.le,h.le⟩,αrep t ⟨hn,h⟩]
      change γ (g t)=B₁ (h₁ t)
      rw [show g t=L-(h₁ t)^2 by linarith only [G t] ]
      exact (E₁ _ ⟨h₁pos t ⟨hn,h⟩,ht⟩).symm
    · subst t
      rw [same ⟨zero_le_one,le_rfl⟩,α1,h₁1,B1]
    · simp [β,not_lt.mpr hn.le,h]
  obtain ⟨δ₀,d₀,H₀⟩:=Metric.mem_nhds_iff.mp win0
  obtain ⟨δ₁,d₁,H₁⟩:=Metric.mem_nhds_iff.mp win1
  let ε:=min δ₀ δ₁
  have ε0:0<ε:=lt_min d₀ d₁
  let I:=Ioo (-ε) (1+ε)
  have Isub:Icc (0:ℝ) 1⊆I:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  have Bs:ContDiffOn ℝ ∞ β I:=by
    apply isOpen_Ioo.contDiffOn_iff.mpr
    intro t ht
    rcases lt_trichotomy t 0 with tneg|t0|tp
    · have htH:h₀ t∈Ioo (-r₀) r₀:=H₀ (by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg tneg]
        have E:ε≤δ₀:=min_le_left _ _
        linarith [ht.1])
      have s:=((B0s.contDiffAt (isOpen_Ioo.mem_nhds htH)).comp t h₀s.contDiffAt)
      exact s.congr_of_eventuallyEq ((eventually_lt_nhds tneg).mono fun q hq=>by simp [β,hq])
    · subst t
      exact (((show ContDiffAt ℝ ∞ B₀ (h₀ 0) by rw [h₀0];exact S0).comp 0 h₀s.contDiffAt)).congr_of_eventuallyEq b0
    · rcases lt_trichotomy t 1 with tlt|t1|tgt
      · have E:β=ᶠ[𝓝 t] α:=
          (show ∀ᶠ q in 𝓝 t,q∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds ⟨tp,tlt⟩).mono
            (fun q hq=>same (Ioo_subset_Icc_self hq))
        exact (αs t ⟨tp.le,tlt.le⟩).congr_of_eventuallyEq E
      · subst t
        exact (((show ContDiffAt ℝ ∞ B₁ (h₁ 1) by rw [h₁1];exact S1).comp 1 h₁s.contDiffAt)).congr_of_eventuallyEq b1
      · have htH:h₁ t∈Ioo (-r₁) r₁:=H₁ (by
          rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr tgt)]
          have E:ε≤δ₁:=min_le_right _ _
          linarith [ht.2])
        have s:=((B1s.contDiffAt (isOpen_Ioo.mem_nhds htH)).comp t h₁s.contDiffAt)
        exact s.congr_of_eventuallyEq ((eventually_gt_nhds tgt).mono fun q hq=>by
          simp [β,not_lt.mpr (zero_le_one.trans hq.le),hq])
  have reg(t:ℝ)(ht:t∈Icc 0 1):ContDiffAt ℝ ∞ β t:=
    Bs.contDiffAt (isOpen_Ioo.mem_nhds (Isub ht))
  have derEq(t:ℝ)(ht:t∈Icc 0 1):deriv β t=deriv α t:=by
    have db:=((reg t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
      (s:=Icc (0:ℝ) 1)
    have da:=((αs t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt (s:=Icc (0:ℝ) 1)
    rw [←db.derivWithin (uniqueDiffOn_Icc_zero_one t ht),
      ←da.derivWithin (uniqueDiffOn_Icc_zero_one t ht),derivWithin_congr same (same ht)]
  refine ⟨ε,ε0,β,Bs,reg,(same ⟨le_rfl,zero_le_one⟩).trans α0,
    (same ⟨zero_le_one,le_rfl⟩).trans α1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht=>(same ht).symm ▸ αclosed ht
  · exact fun t ht=>(same (Ioo_subset_Icc_self ht)).symm ▸ αinner ht
  · intro t ht;rw [derEq t ht];exact αnz t ht
  · rw [derEq 0 ⟨le_rfl,zero_le_one⟩];exact αd0
  · rw [derEq 0 ⟨le_rfl,zero_le_one⟩];exact αp0
  · rw [derEq 1 ⟨zero_le_one,le_rfl⟩];exact αd1
  · rw [derEq 1 ⟨zero_le_one,le_rfl⟩];exact αp1
  · intro s hs;obtain ⟨t,ht,he⟩:=αcover s hs
    exact ⟨t,ht,(same (Ioo_subset_Icc_self ht)).trans he⟩
  · exact fun t ht=>(same (Ioo_subset_Icc_self ht)).trans (αrep t ht)
  · rw [←αlength]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [same ht,derEq t ht]

/-- The actual infinite-strip minimizing isometry has a genuine
common open smooth regular meridian. Its two signed inverse graph
germs provide the exterior branches, not an openness inference from
pointwise infinite differentiability. -/
theorem infiniteAreaStrip_isometric_smooth_meridian_open {c C B D:ℝ}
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
    ∃R>0,∃ε>0,∃(x₀ x₁:ℝ)(β:ℝ→OrbitPlane),
      x₀∈Ioo (-R) R∧x₁∈Ioo (-R) R∧
      ContDiffOn ℝ ∞ β (Ioo (-ε) (1+ε))∧
      (∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t)∧
      β 0=(x₀,0)∧β 1=(x₁,Real.pi)∧
      MapsTo β (Icc 0 1) (Ioo (-R) R×ˢIcc 0 Real.pi)∧
      MapsTo β (Ioo 0 1) (Ioo (-R) R×ˢIoo 0 Real.pi)∧
      (∀t∈Icc 0 1,deriv β t≠0)∧
      (deriv β 0).1=0∧0<(deriv β 0).2∧(deriv β 1).1=0∧0<(deriv β 1).2∧
      (∀s∈Ioo 0 D,∃t∈Ioo 0 1,β t=γ s)∧
      (∀t∈Ioo 0 1,β t=γ ((Real.sqrt D*Real.sin ((Real.pi/2)*t))^2))∧
      (∫t in (0:ℝ)..1,areaSpeed 1 F (β t) (deriv β t))=D:=by
  obtain ⟨⟨G₀⟩,⟨G₁⟩⟩:=infiniteAreaStrip_isometric_pole_graphs hc hC hB hD F A As
    even0 evenπ axisPos hfactor hF hlo hhi hb hk γ hγ isom hTime
  have hp0:0 < infinitePoleFactor A (G₀.x₀,0):=by
    simpa [infinitePoleFactor] using (axisPos G₀.x₀).1
  obtain ⟨r₀,r0,B₀,u₀,u0,B0s,B0,dB0,B0a⟩:=G₀.square_root_open
    (poleFactor_smooth As) (poleFactor_even even0) hp0
  let A':=A∘verticalReflect Real.pi
  have A's:ContDiff ℝ ∞ A':=As.comp (verticalReflect_smooth _)
  have e'(x y:ℝ):A' (x,-y)=A' (x,y):=by
    change A (x,Real.pi- -y)=A (x,Real.pi-y)
    rw [sub_neg_eq_add,evenπ]
  have hp1:0 < infinitePoleFactor A' (G₁.x₀,0):=by
    simpa [infinitePoleFactor,A',verticalReflect] using (axisPos G₁.x₀).2
  obtain ⟨r₁,r1,B₁,u₁,u1,B1s,B1,dB1,B1a⟩:=G₁.opposite_square_root_open
    (poleFactor_smooth A's) (poleFactor_even e') hp1
  have H(t:ℝ)(ht:t∈Ioo 0 D):=infiniteAreaStrip_isometric_regular hc F hF hlo hk γ hγ isom ht
  have reg(t:ℝ)(ht:t∈Ioo 0 D):ContDiffAt ℝ ∞ γ t:=(H t ht).1
  have unit(t:ℝ)(ht:t∈Ioo 0 D):areaMetric 1 F (γ t) (deriv γ t) (deriv γ t)=1:=(H t ht).2.1
  have cont:ContinuousOn γ (Ioo 0 D):=fun t ht=>(reg t ht).continuousAt.continuousWithinAt
  obtain ⟨R,R0,x0,x1,box⟩:=finite_meridian_longitudinal_box hD G₀.x_lim G₁.x_lim cont
  have pos(t:ℝ)(ht:t∈Ioo 0 D):0<F.axial (γ t):=by
    have q:=hγ ht
    exact pos_of_mul_pos_left
      ((mul_pos hc (Real.sin_pos_of_pos_of_lt_pi q.2.1 q.2.2)).trans_le
        (hlo _ ⟨q.1,Ioo_subset_Icc_self q.2⟩)) (Real.exp_pos _).le
  have axis0(x:ℝ):F.axial (x,0)=0:=by
    have E:=hfactor (x,0) ⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩
    rw [completionDensity,Real.sin_zero,zero_mul] at E
    exact (mul_eq_zero.mp E).resolve_right (Real.exp_pos _).ne'
  have axis1(x:ℝ):F.axial (x,Real.pi)=0:=by
    have E:=hfactor (x,Real.pi) ⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩
    rw [completionDensity,Real.sin_pi,zero_mul] at E
    exact (mul_eq_zero.mp E).resolve_right (Real.exp_pos _).ne'
  have image:MapsTo γ (Ioo 0 D) (Ioo (-R) R×ˢIoo 0 Real.pi):=
    fun t ht=>⟨box t ht,(hγ ht).2⟩
  have first:B₀=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (t^2):=Filter.Eventually.mono B0a (fun _ ht=>ht.symm)
  have last:B₁=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (D-t^2):=Filter.Eventually.mono B1a (fun _ ht=>ht.symm)
  obtain ⟨ε,ε0,β,hβ⟩:=smooth_area_meridian_open hD r0 r1 u0 u1 B0s B1s B0 B1 dB0 dB1
    first last reg unit pos ⟨axis0 G₀.x₀,axis1 G₁.x₀⟩ x0 x1 image
  exact ⟨R,R0,ε,ε0,G₀.x₀,G₁.x₀,β,x0,x1,hβ⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
end
