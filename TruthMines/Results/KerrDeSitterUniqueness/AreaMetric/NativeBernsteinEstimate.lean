module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinConstant
import Mathlib.Tactic

/-! # The all-angular-momentum rotation gradient estimate (Theorem 15).
The normalized cutoff ball and the nearest-axis potential are derived from
the genuine native field equations. The final coefficient is independent of
the aspect ratio, angular momentum and cosmological constant. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "Bπ" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

set_option maxHeartbeats 1500000 in
theorem native_all_j_rotation_bound {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ J m:ℝ}(hm:0<μ)(hΛ:0<Λ)(m0:0<m)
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
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J)
    (area:m≤finiteAreaDistance μ F Dπ (0,0) (0,Real.pi))
    {p:Plane}(hp:p∈Ωπ):
    Real.sqrt (rotationSq μ F p/Real.exp (2*F.conformal p))≤
      (1.3e22:ℝ)*|J|/(Λ^2*Real.sqrt Λ*(2*Real.pi*m)^4):=by
  let d:=nearestRodDistance μ F p
  let k:ℝ:=(37/1250)*Real.sqrt Λ
  let R:ℝ:=(3/50)*d
  have s0:=Real.sqrt_pos.2 hΛ
  have k0:0<k:=mul_pos (by norm_num) s0
  have T14(q:Plane)(hq:q∈Ωπ): (nearestRodDistance μ F q)^2*energy μ F q≤24∧
      k*nearestRodDistance μ F q≤F.axial q∧
      (F.axial q)^2≤2156*nearestRodDistance μ F q∧F.axial q≤2156/k:=by
    have H:=native_all_j_area_metric_estimates hm hΛ S shiftEq every us vs as ys U V A
      (fun q hq=>(uvp q hq).2) vr ar yr strut0 strutπ hq
    dsimp only at H
    refine ⟨H.1,?_,H.2.2.1,?_⟩
    · convert H.2.1 using 1 <;> unfold k <;> norm_num
    · refine H.2.2.2.trans (le_of_eq ?_)
      unfold k;field_simp [s0.ne'];ring
  have up:=reflected_profile_positive (fun z hz=>(uvp z hz).1)
    (fun x y=>(ur x y).1) (fun x y=>(ur x y).2.1) (fun x y=>(ur x y).2.2.1) (fun x y=>(ur x y).2.2.2)
  have vp:=reflected_profile_positive (fun z hz=>(uvp z hz).2)
    (fun x y=>(vr x y).1) (fun x y=>(vr x y).2.1) (fun x y=>(vr x y).2.2.1) (fun x y=>(vr x y).2.2.2)
  let L:=fun q:Plane=>v q*Real.exp (a q)
  have Ls:Continuous L:=vs.continuous.mul (Real.continuous_exp.comp as.continuous)
  have L0(q:Plane):0<L q:=mul_pos (vp q) (Real.exp_pos _)
  have den(q:Plane):completionDensity F q=Real.sin q.2*L q:=by rw [completionDensity,V,A];unfold L;ring
  have cont:Continuous (completionDensity F):=by rw [funext den];exact (Real.continuous_sin.comp continuous_snd).mul Ls
  have aD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  obtain ⟨p₀,hp₀,minp⟩:=(isCompact_Icc.prod isCompact_Icc : IsCompact Dπ).exists_isMinOn ⟨_,aD⟩ Ls.continuousOn
  let C:ℝ:=(L p₀)⁻¹
  have C0:0<C:=inv_pos.mpr (L0 _)
  have density(z:Plane)(hz:z∈Dπ):Real.sin z.2≤C*|completionDensity F z|:=by
    have sine:=Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2
    rw [den,abs_of_nonneg (mul_nonneg sine (L0 _).le)]
    have X:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (minp hz) sine) C0.le
    have E:C*(Real.sin z.2*L p₀)=Real.sin z.2:=by dsimp [C];field_simp [(L0 _).ne']
    rwa [E] at X
  have Vreg:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have pos(z:Plane)(hz:z.2∈Ioo 0 Real.pi):0<F.axial z:=by
    rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2) (vp _)
  have V0:=pos p hp.2
  have neg0:0<lowerRodDistance μ F p:=by
    by_contra! bad
    have hz:lowerRodDistance μ F p=0:=le_antisymm bad ENNReal.toReal_nonneg
    have pD: p∈Dπ:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    have eq:=rod_distance_separates_regular hm C0 cont density pD aD hp.2
      (show finiteAreaDistance μ F Dπ p (0,0)=0 by rw [rod_distance_symmetric];exact hz)
    exact hp.2.1.not_ge (by rw [eq])
  have negπ:0<upperRodDistance μ F p:=by
    by_contra! bad
    have hz:upperRodDistance μ F p=0:=le_antisymm bad ENNReal.toReal_nonneg
    have pD: p∈Dπ:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    have eq:=rod_distance_separates_regular hm C0 cont density pD bD hp.2
      (show finiteAreaDistance μ F Dπ p (0,Real.pi)=0 by rw [rod_distance_symmetric];exact hz)
    exact hp.2.2.not_ge (by rw [eq])
  have d0:0<d:=lt_min neg0 negπ
  have R0:0<R:=mul_pos (by norm_num) d0
  have Rd:R<d:=by dsimp [R];linarith only [d0]
  have ks(z:Plane)(hz:z∈Bπ):ContDiffAt ℝ ∞ F.k z:=by
    unfold Routhian.VacuumFields.k Routhian.logArea
    rw [A];exact as.contDiffAt.add (Vreg.contDiffAt.log (pos _ hz.2).ne')
  have wr(z:Plane)(hz:z∈Bπ):ContDiffAt ℝ ∞ (logRadius F) z:=Vreg.contDiffAt.log (pos _ hz.2).ne'
  have kr:ContDiffOn ℝ ∞ F.k Bπ:=fun z hz=>(ks z hz).contDiffWithinAt
  have xreg:ContDiffOn ℝ ∞ (bernsteinX R μ F) Bπ:=by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_const.mul ((scale_C (ks z hz)).mul
      (cd_dot μ (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using wr z hz)
        (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using wr z hz)))
  have yreg:ContDiffOn ℝ ∞ (bernsteinY R μ F) Bπ:=by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    unfold bernsteinY spinSq rotationSq
    exact contDiffAt_const.mul ((scale_C (ks z hz)).mul
      ((cd_dot μ (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ys.contDiffAt)
        (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ys.contDiffAt)).div
          (Vreg.contDiffAt.pow 4) (pow_ne_zero _ (pos _ hz.2).ne')))
  have parity(b:ℝ)(ve:∀z,v (horizontalReflect b z)=v z)
      (ae:∀z,a (horizontalReflect b z)=a z)(ye:∀z,F.twist (horizontalReflect b z)=F.twist z):
      (∀z,F.k (horizontalReflect b z)=F.k z)∧
      (∀z∈Bπ,bernsteinX R μ F (horizontalReflect b z)=bernsteinX R μ F z)∧
      (∀z∈Bπ,bernsteinY R μ F (horizontalReflect b z)=bernsteinY R μ F z)∧
      ∀c₀ z,normalizedTwist F c₀ (-2) (horizontalReflect b z)=normalizedTwist F c₀ (-2) z:=by
    have Ve(z:Plane):F.axial (horizontalReflect b z)=F.axial z:=by rw [V,V,ve];rfl
    have We(z:Plane):logRadius F (horizontalReflect b z)=logRadius F z:=by unfold logRadius;rw [Ve]
    have K(z:Plane):F.k (horizontalReflect b z)=F.k z:=by unfold Routhian.VacuumFields.k Routhian.logArea;rw [A,ae,Ve]
    refine ⟨K,?_,?_,?_⟩
    · intro z hz;unfold bernsteinX gradSq scale
      rw [K,horizontal_reflect_gradient μ b ((wr z hz).differentiableAt (by simp)) We]
    · intro z hz;unfold bernsteinY spinSq rotationSq scale
      rw [K,Ve,horizontal_reflect_gradient μ b (ys.differentiable (by simp) _) ye]
    · intro c₀ z;unfold normalizedTwist expWeight;rw [ye,We]
  obtain ⟨kl,xl,yl,el⟩:=parity 0 (fun z=>by simpa [horizontalReflect] using (vr z.1 z.2).1)
    (fun z=>by simpa [horizontalReflect] using (ar z.1 z.2).1)
    (fun z=>by simpa [horizontalReflect] using (yr z.1 z.2).1)
  obtain ⟨kr',xu,yu,eu⟩:=parity (2*Real.pi) (fun z=>(vr z.1 z.2).2.1) (fun z=>(ar z.1 z.2).2.1) (fun z=>(yr z.1 z.2).2)
  have left(x y:ℝ)(_ :y∈Ioo 0 Real.pi):F.k (2*0-x,y)=F.k (x,y):=by simpa [horizontalReflect] using kl (x,y)
  have right(x y:ℝ)(_ :y∈Ioo 0 Real.pi):F.k (2*Real.pi-x,y)=F.k (x,y):=kr' (x,y)
  have pD:p∈Dπ:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have O:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have OD:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have Vlow(z:Plane)(hz:z∈Dπ):k*nearestRodDistance μ F z≤F.axial z:=by
    have cl:closure Ωπ=Dπ:=by
      change closure (Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi)=Icc 0 Real.pi×ˢIcc 0 Real.pi
      simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
    letI:NeBot (𝓝[Ωπ] z):=mem_closure_iff_nhdsWithin_neBot.mp (by rw [cl];exact hz)
    have C:ContinuousOn (fun z=>k*nearestRodDistance μ F z) Dπ:=continuousOn_const.mul (nearestRodDistance_continuous μ F cont.continuousOn)
    exact le_of_tendsto_of_tendsto ((C z hz).tendsto.mono_left (nhdsWithin_mono z OD))
      (Vreg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((show ∀ᶠ q in 𝓝[Ωπ] z,q∈Ωπ from self_mem_nhdsWithin).mono fun q hq=>(T14 q hq).2.1)
  obtain ⟨range,twistBound⟩:=native_twist_nearest_axis_bounds hm hΛ m0 k0 S us vs as ys ss U V A up vp
    (fun x y=>(sr x y).1) (fun x y=>(sr x y).2) shiftEq Yaxis area (fun q hq=>(T14 q hq).2.1)
  obtain ⟨c₀,hc,ηbound⟩:=twist_control_on_area_ball m0 k0 cont.continuousOn area
    (fun q _ hy=>pos q hy) Vlow range twistBound pD
  have ηreg:ContDiffOn ℝ ∞ (normalizedTwist F c₀ (-2)) Bπ:=by
    intro q hq
    apply ContDiffAt.contDiffWithinAt
    exact (ys.contDiffAt.sub contDiffAt_const).mul (contDiffAt_const.mul (wr q hq)).exp
  let B:ℝ:=8*|J|/(k*(m/2))^4*(53/47:ℝ)^4
  let K:ℝ:=B*(50/47:ℝ)^8*(F.axial p)^2
  have B0:0≤B:=by unfold B;positivity
  have K0:0≤K:=mul_nonneg (mul_nonneg B0 (by norm_num)) (sq_nonneg _)
  have edge0(q:Plane)(_ :q∈Dπ)(h:q.2=0):F.axial q=0:=by rw [V,h,Real.sin_zero,zero_mul]
  have edgeπ(q:Plane)(_ :q∈Dπ)(h:q.2=Real.pi):F.axial q=0:=by rw [V,h,Real.sin_pi,zero_mul]
  have eB(q:Plane)(hq:q∈Dπ)(hy:q.2∈Ioo 0 Real.pi)(near:finiteAreaDistance μ F Dπ p q≤R):
      |normalizedTwist F c₀ (-2) q|≤K:=by
    have H:=ηbound q hq hy near
    have L:=axial_growth_on_area_ball hm C0 R0 cont density kr (fun q hq=>pos q hq.2)
      edge0 edgeπ left right Vreg (fun q hq=>(T14 q hq).1) hp hq Rd near
    change F.axial q*(d-R)^4≤F.axial p*d^4 at L
    have L':F.axial q*(47/50:ℝ)^4*d^4≤F.axial p*d^4:=by
      convert L using 1 <;> unfold R <;> ring
    have vq:F.axial q≤(50/47:ℝ)^4*F.axial p:=by
      have h: F.axial q*(47/50:ℝ)^4≤F.axial p:=(mul_le_mul_iff_of_pos_right (pow_pos d0 4)).mp L'
      norm_num at h ⊢
      linarith only [h]
    have sq:=pow_le_pow_left₀ (pos q hy).le vq 2
    have hh:=mul_le_mul_of_nonneg_left sq B0
    change |normalizedTwist F c₀ (-2) q|≤B*(F.axial q)^2 at H
    exact H.trans (by unfold K; nlinarith only [hh])
  have Ybd:=bernstein_on_area_ball hm hΛ.le C0 R0 S shiftEq every cont density kr (fun q hq=>pos q hq.2)
    edge0 edgeπ left right Vreg.contDiffOn ys.contDiffOn xreg yreg ηreg
    (fun x y hy=>by simpa [horizontalReflect] using xl (x,y) ⟨mem_univ _,hy⟩)
    (fun x y hy=>xu (x,y) ⟨mem_univ _,hy⟩)
    (fun x y hy=>by simpa [horizontalReflect] using yl (x,y) ⟨mem_univ _,hy⟩)
    (fun x y hy=>yu (x,y) ⟨mem_univ _,hy⟩)
    (fun x y _=>by simpa [horizontalReflect] using el c₀ (x,y))
    (fun x y _=>eu c₀ (x,y)) hp Rd K0
    (fun q hq near=>ball_small_energy cont.continuousOn pD (OD hq) d0 near (T14 q hq).1
      (pos q hq.2) (Vreg.differentiable (by simp) q))
    eB
  have j0:=spinSq_nonneg μ F p
  have sqrtBd:R*Real.sqrt (spinSq μ F p)≤7*K:=by
    apply (sq_le_sq₀ (mul_nonneg R0.le (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) K0)).mp
    rw [mul_pow,Real.sq_sqrt j0]
    change R^2*spinSq μ F p≤46*K^2 at Ybd
    nlinarith only [Ybd,sq_nonneg K]
  have vp3:(F.axial p)^3≤2156^2*d/k:=by
    obtain ⟨_,_,H1,H2⟩:=T14 p hp
    have H3:=mul_le_mul H1 H2 V0.le (by positivity:0≤(2156:ℝ)*nearestRodDistance μ F p)
    change (F.axial p)^2*F.axial p≤2156*d*(2156/k) at H3
    convert H3 using 1 <;> ring
  have rate:F.axial p*Real.sqrt (spinSq μ F p)≤bernsteinConstant*|J|/(k^5*m^4):=by
    have L:=mul_le_mul_of_nonneg_left sqrtBd V0.le
    have E:F.axial p* (7*K)=
        7*B*(50/47:ℝ)^8*(F.axial p)^3:=by unfold K;ring
    rw [E] at L
    have L0:R*(F.axial p*Real.sqrt (spinSq μ F p))≤7*B*(50/47:ℝ)^8*(F.axial p)^3:=by
      convert L using 1 <;> ring
    have L':R*(F.axial p*Real.sqrt (spinSq μ F p))≤
      7*B*(50/47:ℝ)^8*(2156^2*d/k):=
      L0.trans (mul_le_mul_of_nonneg_left vp3 (mul_nonneg (mul_nonneg (by norm_num) B0) (by norm_num)))
    apply (mul_le_mul_iff_of_pos_left R0).mp
    refine L'.trans (le_of_eq ?_)
    unfold R B bernsteinConstant
    field_simp [k0.ne',m0.ne'] <;> ring
  have metric:F.axial p*Real.sqrt (spinSq μ F p)=
      Real.sqrt (rotationSq μ F p/Real.exp (2*F.conformal p)):=by
    have A:scale F.k p=(areaScale F p)⁻¹:=by unfold scale areaScale;rw [show (-2:ℝ)*F.k p=-(2*F.k p) by ring,Real.exp_neg]
    have rot0:0≤rotationSq μ F p:=by unfold rotationSq conformalDot; simp only [←sq];positivity
    have E:(F.axial p*Real.sqrt (spinSq μ F p))^2=
        (Real.sqrt (rotationSq μ F p/Real.exp (2*F.conformal p)))^2:=by
      rw [mul_pow,Real.sq_sqrt j0,Real.sq_sqrt (div_nonneg rot0 (Real.exp_nonneg _))]
      unfold spinSq;rw [A,areaScale_eq F V0];field_simp [V0.ne',(Real.exp_pos (2*F.conformal p)).ne']
    exact le_antisymm
      ((sq_le_sq₀ (mul_nonneg V0.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp E.le)
      ((sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg V0.le (Real.sqrt_nonneg _))).mp E.ge)
  rw [←metric]
  exact rate.trans (bernstein_area_constant hΛ m0)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
