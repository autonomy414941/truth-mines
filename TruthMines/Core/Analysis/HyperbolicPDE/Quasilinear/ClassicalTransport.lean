module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.StrongCauchy
public import Mathlib.MeasureTheory.Integral.Average

/-! # The pointwise hyperbolic equation on the common physical slab -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped BoundedContinuousFunction Topology ContDiff SchwartzMap BesselPotentialSpace LineDeriv InnerProductSpace NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Piv" => Lp Val 2 volX

/-- Native Sobolev observation of one actual spatial derivative in a finite
orthonormal frame agrees with the physical continuous representative everywhere. -/
private theorem physical_jet_observation (b:OrthonormalBasis (Fin 3) ℝ X) (j:ℕ) (a:Fin j→Fin 3) :
    ∃J:H^{((0+j+2:ℕ):ℝ)}(X)→L[ℂ](X→ᵇℂ),
      ∀(F:Piv) (f:X→Val) (h:ι→H^{((0+j+2:ℕ):ℝ)}(X)),
      Continuous f → ⇑F=ᵐ[volX]f → (∀i,physical (0+j+2) (h i)=embed (coordinate i F)) →
      ∀x i,J (h i) x=((frameJet b f x a) i:ℂ) := by
  obtain ⟨D,d⟩:=nativeContinuous_frameJet b 0 j a
  refine ⟨(nativeContinuous 0).comp D,fun F f h cf rf hp x i=>?_⟩
  obtain ⟨u,su,ru,z⟩:=native_vector_representative b (0+j) F h hp
  have e:u=f:=(su.continuous.ae_eq_iff_eq volX cf).1 (ru.symm.trans rf)
  exact ((d _).2.1 x).trans (by simpa only [e] using z j (by omega) a x i)

/-- Continuous time dependence at all native spatial orders is visible as
joint continuity of every actual spatial derivative in spacetime coordinates. -/
theorem continuous_physical_frame_jets (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (F:ℝ→Piv) (f:ℝ→X→Val)
    (cf:∀t∈I,Continuous (f t)) (rf:∀t∈I,⇑(F t)=ᵐ[volX] f t)
    (lifts:∀(k:ℕ)(i:ι),∃h:ℝ→H^{(k:ℝ)}(X),ContinuousOn h I ∧ ∀t∈I,physical k (h t)=embed (coordinate i (F t)))
    (j:ℕ) (a:Fin j→Fin 3):ContinuousOn (fun p:ℝ×X=>frameJet b (f p.1) p.2 a) (I×ˢuniv) := by
  classical
  choose h ch ph using (fun i:ι=>lifts (0+j+2) i)
  obtain ⟨J,obs⟩:=physical_jet_observation (ι:=ι) b j a
  let V:=fun (i:ι)(p:ℝ×X)=>J (h i p.1) p.2
  have cv(i:ι):ContinuousOn (V i) (I×ˢuniv):=by
    have lhs:ContinuousOn (fun p:ℝ×X=>J (h i p.1)) (I×ˢuniv):=
      J.continuous.comp_continuousOn ((ch i).comp continuous_fst.continuousOn (fun _ hp=>hp.1))
    exact continuous_eval.comp_continuousOn (lhs.prodMk continuous_snd.continuousOn)
  have val(t:ℝ)(ti:t∈I)(x:X)(i:ι):V i (t,x)=((frameJet b (f t) x a) i:ℂ):=
    obs _ _ _ (cf t ti) (rf t ti) (fun k=>ph k t ti) x i
  have vv:=vectorRealization (ι:=ι) |>.continuous.comp_continuousOn (continuousOn_pi.2 cv)
  apply vv.congr
  intro p hp
  ext i
  change (frameJet b (f p.1) p.2 a) i=(V i p).re
  rw [val p.1 hp.1 p.2 i,Complex.ofReal_re]

/-- Spatial derivatives of every order of the physical representatives converge
uniformly on the entire closed slab, with no compact restriction in space. -/
theorem uniform_physical_frame_jets (b:OrthonormalBasis (Fin 3) ℝ X) (D δ:ℝ)
    (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val)
    (cf:∀a t,t∈Icc (-δ) δ→Continuous (f a t)) (rf:∀a t,t∈Icc (-δ) δ→⇑(F a t)=ᵐ[volX]f a t)
    (dep:NativeDataContinuity b D δ F) (s:ℕ→SmoothCauchyBall (ι:=ι) b D) (c:SmoothCauchyBall (ι:=ι) b D)
    (init:Tendsto (fun n=>F (s n) 0) atTop (𝓝 (F c 0)))
    (all:∀j,∃B:ℝ,∀n,frameEnergy b (s n).val (5+j+1)≤B) (j:ℕ) (a:Fin j→Fin 3):
    TendstoUniformlyOn (fun (n:ℕ) (p:ℝ×X)=>frameJet b (f (s n) p.1) p.2 a)
      (fun p=>frameJet b (f c p.1) p.2 a) atTop (Icc (-δ) δ×ˢuniv) := by
  classical
  let I:=Icc (-δ) δ
  obtain ⟨J,obs⟩:=physical_jet_observation (ι:=ι) b j a
  choose h _ hp using (fun (q:SmoothCauchyBall (ι:=ι) b D)(i:ι)=>dep.lifts q (0+j+2) i)
  let Z:=fun (q:SmoothCauchyBall (ι:=ι) b D)(p:ℝ×X)(i:ι)=>J (h q i p.1) p.2
  have conv(i:ι):TendstoUniformlyOn (fun n p=>Z (s n) p i) (fun p=>Z c p i) atTop (I×ˢuniv):=by
    have nc:=dep.sequential s c init all (0+j+2) i (fun n=>h (s n) i) (h c i) (fun n=>hp (s n) i) (hp c i)
    have obs':=J.uniformContinuous.comp_tendstoUniformlyOn nc
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 obs' ε ep] with n hn
    exact fun p ht=>(BoundedContinuousFunction.dist_coe_le_dist p.2).trans_lt (hn p.1 ht.1)
  have zlim:=uniform_tuple_on (I×ˢuniv) conv
  have vl:=vectorRealization (ι:=ι) |>.uniformContinuous.comp_tendstoUniformlyOn zlim
  have eqn(q:SmoothCauchyBall (ι:=ι) b D)(p:ℝ×X)(hp':p∈I×ˢuniv):
      vectorRealization (Z q p)=frameJet b (f q p.1) p.2 a:=by
    ext i
    change (Z q p i).re=_
    rw [show Z q p i=((frameJet b (f q p.1) p.2 a) i:ℂ) from
      obs _ _ _ (cf q p.1 hp'.1) (rf q p.1 hp'.1) (fun k=>hp q k p.1 hp'.1) p.2 i,Complex.ofReal_re]
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 vl ε ep] with n hn
  exact fun p hp'=>by simpa only [Function.comp_apply,eqn c p hp',eqn (s n) p hp'] using hn p hp'

/-- All physical first spatial derivatives are uniformly bounded throughout a
single low-energy data ball, irrespective of its unbounded higher seminorms. -/
theorem base_physical_gradient_bound (b:OrthonormalBasis (Fin 3) ℝ X) (D δ:ℝ)
    (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val)
    (cf:∀a t,t∈Icc (-δ) δ→Continuous (f a t)) (rf:∀a t,t∈Icc (-δ) δ→⇑(F a t)=ᵐ[volX]f a t)
    (base:UniformBaseControl b D δ F):
    ∃B:ℝ,0≤B ∧ ∀a t,t∈Icc (-δ) δ→∀x d,‖fderiv ℝ (f a t) x (b d)‖≤B := by
  classical
  obtain ⟨C,c0,all⟩:=base
  choose J obs using (fun d:Fin 3=>physical_jet_observation (ι:=ι) b 1 (fun _=>d))
  obtain ⟨L,down⟩:=lower_native_physical 5 (0+1+2) (by decide)
  let m:=fun d:Fin 3=>‖J d‖*(‖L‖*C)
  have mp(d:Fin 3):0≤m d:=by dsimp [m];positivity
  let B:=‖vectorRealization (ι:=ι)‖ * ∑d:Fin 3,m d
  refine ⟨B,mul_nonneg (norm_nonneg _) (sum_nonneg fun d _=>mp d),fun a t ti x d=>?_⟩
  choose h _ hh using all a
  let v:ι→ℂ:=fun i=>J d (L (h i t)) x
  have repr(i:ι):v i=((fderiv ℝ (f a t) x (b d)) i:ℂ):=by
    have eq:=obs d (F a t) (f a t) (fun i=>L (h i t)) (cf a t ti) (rf a t ti) (fun i=>(down _).trans (hh i t ti).1) x i
    simpa only [v,frameJet,iteratedFDeriv_one_apply] using eq
  have nv:‖v‖≤m d:=(pi_norm_le_iff_of_nonneg (mp _)).2 (fun i=>
    ((J d (L (h i t))).norm_coe_le_norm x).trans (((J d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh i t ti).2 (norm_nonneg _))) (norm_nonneg _))))
  have vv: vectorRealization v=fderiv ℝ (f a t) x (b d):=by
    ext i
    change (v i).re=_
    rw [repr,Complex.ofReal_re]
  rw [←vv]
  exact (vectorRealization.le_opNorm v).trans (mul_le_mul_of_nonneg_left (nv.trans
    (single_le_sum (s:=univ) (f:=m) (fun d _=>mp d) (mem_univ d))) (norm_nonneg _))

/-- Uniform temporal displacement of every solution from the initial slice.
The same speed works throughout the H⁵ ball, not just on bounded C∞ sets. -/
theorem common_time_displacement (b:OrthonormalBasis (Fin 3) ℝ X) (D δ:ℝ) (dp:0<δ)
    (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val)
    (cf:∀a t,t∈Icc (-δ) δ→Continuous (f a t)) (rf:∀a t,t∈Icc (-δ) δ→⇑(F a t)=ᵐ[volX]f a t)
    (base:UniformBaseControl b D δ F) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)
    (sa:∀d,ContDiff ℝ 1 (A d)) (sg:ContDiff ℝ 1 g)
    (pde:∀a t,t∈Ioo (-δ) δ→∀x,HasDerivAt (fun s=>f a s x) (physicalTransport b A g t (f a t) x) t):
    ∃C:ℝ,0≤C ∧ ∀a t,t∈Ioo (-δ) δ→∀x,‖f a t x-f a 0 x‖≤C*|t| := by
  classical
  obtain ⟨B,b0,grad⟩:=base_physical_gradient_bound b D δ F f cf rf base
  choose m mp mb _ using (fun d=>compact_coefficient_global (A d) (sa d) (a₀ d) Q cq (fun p hp=>(off p hp).1 d))
  obtain ⟨G,g0,gb,_⟩:=compact_coefficient_global g sg 0 Q cq (fun p hp=>(off p hp).2)
  let C:=(∑d:Fin 3,m d*B)+G
  have c0:0≤C:=add_nonneg (sum_nonneg (fun d _=>mul_nonneg (mp d) b0)) g0
  have rate(a:SmoothCauchyBall (ι:=ι) b D)(t:ℝ)(ti:t∈Ioo (-δ) δ)(x:X):
      ‖physicalTransport b A g t (f a t) x‖≤C:=by
    let p:=coefficientPhase t (f a t) x
    let v:=fun d:Fin 3=>fderiv ℝ (f a t) x (b d)
    calc ‖physicalTransport b A g t (f a t) x‖ ≤ ‖∑d:Fin 3,A d p (v d)‖ + ‖g p‖:=norm_add_le _ _
         _ ≤ _:=add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun d _=>((A d p).le_opNorm _).trans
           (mul_le_mul (mb d p) (grad a t (Ioo_subset_Icc_self ti) x d) (norm_nonneg _) (mp d)))) (gb p)
  refine ⟨C,c0,fun a t ti x=>?_⟩
  have zero:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr dp,dp⟩
  simpa only [sub_zero,Real.norm_eq_abs] using (convex_Ioo (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs=>(pde a s hs x).hasDerivWithinAt) (fun s hs=>rate a s hs x) zero ti

/-- The actual right-hand side is jointly continuous in space and time on the
same slab. It is therefore a genuine continuous representative of strong
L² time derivatives, not merely a measurable family of changing versions. -/
theorem continuous_physical_rate (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (F:ℝ→Piv) (f:ℝ→X→Val)
    (cf:∀t∈I,Continuous (f t)) (rf:∀t∈I,⇑(F t)=ᵐ[volX] f t)
    (lifts:∀(k:ℕ)(i:ι),∃h:ℝ→H^{(k:ℝ)}(X),ContinuousOn h I ∧ ∀t∈I,physical k (h t)=embed (coordinate i (F t)))
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (ca:∀d,Continuous (A d)) (cg:Continuous g):
    ContinuousOn (fun p:ℝ×X=>f p.1 p.2) (I×ˢuniv) ∧
    ContinuousOn (fun p:ℝ×X=>physicalTransport b A g p.1 (f p.1) p.2) (I×ˢuniv) := by
  have jet:=continuous_physical_frame_jets b I F f cf rf lifts
  have cv:ContinuousOn (fun p:ℝ×X=>f p.1 p.2) (I×ˢuniv):=by
    simpa only [frameJet,iteratedFDeriv_zero_apply] using jet 0 (fun i=>Fin.elim0 i)
  have cp:ContinuousOn (fun p:ℝ×X=>coefficientPhase p.1 (f p.1) p.2) (I×ˢuniv):=
    continuous_id.continuousOn.prodMk cv
  have cd(d:Fin 3):ContinuousOn (fun p:ℝ×X=>fderiv ℝ (f p.1) p.2 (b d)) (I×ˢuniv):=by
    simpa only [frameJet,iteratedFDeriv_one_apply] using jet 1 (fun _=>d)
  exact ⟨cv,(continuousOn_finsetSum _ fun d _=>((ca d).comp_continuousOn cp).clm_apply (cd d)).add
    (cg.comp_continuousOn cp)⟩

/-- Local spatial averaging is a bounded observation on the actual real L²
pivot; the inner product with the true ball indicator implements the set integral. -/
private def localMean (x:X) (r:ℝ):Lp ℝ 2 volX→L[ℝ]ℝ:=
  ((volX).real (Metric.ball x r))⁻¹ • (innerSL ℝ (indicatorConstLp (μ:=volX) (s:=Metric.ball x r) 2 measurableSet_ball
    (measure_ball_lt_top (μ:=volX)).ne (1:ℝ)))

private theorem localMean_rep (x:X) (r:ℝ) (u:Lp ℝ 2 volX) (f:X→ℝ) (rep:⇑u=ᵐ[volX] f):
    localMean x r u=⨍y in Metric.ball x r,f y ∂volX := by
  rw [setAverage_eq]
  change ((volX).real (Metric.ball x r))⁻¹ • ⟪indicatorConstLp (μ:=volX) (s:=Metric.ball x r) 2 measurableSet_ball
    (measure_ball_lt_top (μ:=volX)).ne (1:ℝ),u⟫_ℝ=_
  rw [L2.inner_indicatorConstLp_one]
  exact congrArg (((volX).real (Metric.ball x r))⁻¹ • ·) (integral_congr_ae (rep.filter_mono ae_restrict_le))

/-- At a fixed spatial point, local averages converge uniformly over any
compact time interval for every jointly continuous physical representative. -/
private theorem localMeans_uniform (I:Set ℝ) (cI:IsCompact I) (Q:ℝ→Lp ℝ 2 volX) (q:ℝ→X→ℝ)
    (cq:ContinuousOn (fun p:ℝ×X=>q p.1 p.2) (I×ˢuniv)) (rq:∀t∈I,⇑(Q t)=ᵐ[volX] q t) (x:X):
    TendstoUniformlyOn (fun (n:ℕ)(t:ℝ)=>localMean x (1/((n:ℝ)+1)) (Q t)) (fun t=>q t x) atTop I := by
  classical
  let K:=I×ˢMetric.closedBall x 1
  have u:UniformContinuousOn (fun p:ℝ×X=>q p.1 p.2) K:=
    (cI.prod (isCompact_closedBall x 1)).uniformContinuousOn_of_continuous (cq.mono (fun _ hp=>⟨hp.1,mem_univ _⟩))
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε ep
  obtain ⟨δ,dp,near⟩:=Metric.uniformContinuousOn_iff.1 u ε ep
  have ev:= (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds (lt_min (by norm_num:0<(1:ℝ)) dp))
  filter_upwards [ev] with n small
  intro t ti
  let r:=1/((n:ℝ)+1)
  have rp:0<r:=by dsimp [r];positivity
  have ballFin:volX (Metric.ball x r)≠⊤:=measure_ball_lt_top.ne
  have ballPos:volX (Metric.ball x r)≠0:=(Metric.measure_ball_pos volX x rp).ne'
  have integ:IntegrableOn (q t) (Metric.ball x r) volX:=
    (integrableOn_Lp_of_measure_ne_top (Q t) fact_one_le_two_ennreal.elim ballFin).congr ((rq t ti).filter_mono ae_restrict_le)
  have osc(y:X)(hy:y∈Metric.ball x r):|q t x-q t y|<ε:=by
    have yd:dist y x<r:=hy
    have yr:dist y x<1:=yd.trans (lt_min_iff.1 small).1
    have pd:dist (t,x) (t,y)<δ:=by simpa [Prod.dist_eq,dist_comm x y] using yd.trans (lt_min_iff.1 small).2
    have result:=near (t,x) (show (t,x)∈K from ⟨ti,Metric.mem_closedBall_self zero_le_one⟩)
      (t,y) (show (t,y)∈K from ⟨ti,yr.le⟩) pd
    simpa only [Real.dist_eq] using result
  obtain ⟨lo,hlo,zlo⟩:=exists_le_setAverage ballPos ballFin integ
  obtain ⟨hi,hhi,zhi⟩:=exists_setAverage_le ballPos ballFin integ
  rw [localMean_rep x r (Q t) (q t) (rq t ti),Real.dist_eq]
  apply abs_lt.2
  exact ⟨by linarith [(abs_lt.1 (osc hi hhi)).1],by linarith [(abs_lt.1 (osc lo hlo)).2]⟩

/-- Strong L² differentiation with jointly continuous field and velocity
representatives is actual pointwise time differentiation. No boundedness of
point evaluation as a functional on L² is assumed. -/
theorem pointwise_time_derivative (δ:ℝ) (F W:ℝ→Piv) (f q:ℝ→X→Val)
    (cf:ContinuousOn (fun p:ℝ×X=>f p.1 p.2) (Icc (-δ) δ×ˢuniv))
    (cq:ContinuousOn (fun p:ℝ×X=>q p.1 p.2) (Icc (-δ) δ×ˢuniv))
    (rf:∀t∈Icc (-δ) δ,⇑(F t)=ᵐ[volX] f t) (rq:∀t∈Icc (-δ) δ,⇑(W t)=ᵐ[volX] q t)
    (der:∀t∈Ioo (-δ) δ,HasDerivAt F (W t) t):
    ∀t∈Ioo (-δ) δ,∀x,HasDerivAt (fun s=>f s x) (q t x) t := by
  intro t ti x
  let I:=Icc (-δ) δ
  have coord(p:ℝ→Piv)(v:ℝ→X→Val)(rv:∀t∈I,⇑(p t)=ᵐ[volX] v t)(i:ι)(s:ℝ)(hi:s∈I):
      ⇑(coordinate i (p s))=ᵐ[volX] (fun y=>v s y i):=by
    filter_upwards [(EuclideanSpace.proj i:Val→L[ℝ]ℝ).coeFn_compLpL (p s),rv s hi] with y h a
    change ((EuclideanSpace.proj i:Val→L[ℝ]ℝ).compLpL 2 volX (p s)) y=_
    rw [h,a];rfl
  have each(i:ι):HasDerivAt (fun s=>f s x i) (q t x i) t:=by
    let pr:= (EuclideanSpace.proj i:Val→L[ℝ]ℝ)
    have v:=localMeans_uniform I isCompact_Icc (fun s=>coordinate i (F s)) (fun s y=>f s y i)
      (pr.continuous.comp_continuousOn cf) (coord F f rf i) x
    have w:=localMeans_uniform I isCompact_Icc (fun s=>coordinate i (W s)) (fun s y=>q s y i)
      (pr.continuous.comp_continuousOn cq) (coord W q rq i) x
    apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (w.mono Ioo_subset_Icc_self)
      (.of_forall fun n r hr=>?_) (fun r hr=>v.tendsto_at (Ioo_subset_Icc_self hr)) ti
    exact (localMean x (1/((n:ℝ)+1))).hasFDerivAt.comp_hasDerivAt r
      ((coordinate i).hasFDerivAt.comp_hasDerivAt r (der r hr))
  let S:=PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)
  have all':HasDerivAt (fun s i=>f s x i) (fun i=>q t x i) t:=hasDerivAt_pi.2 each
  exact S.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t all'


/-- The common solution map satisfies the actual finite symmetric system at
every spacetime point in the open slab, with all pure spatial jets jointly
continuous up to its boundary and one L² stability constant for all data. -/
theorem constructed_pointwise_symmetric_system (b:OrthonormalBasis (Fin 3) ℝ X) (T:ℝ≥0) (ht:0<T)
    (D:ℝ) (d0:0≤D) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)
    (sa:∀d,ContDiff ℝ ∞ (A d)) (sg:ContDiff ℝ ∞ g) (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃δ M:ℝ,0<δ ∧ δ<(T:ℝ) ∧ 0≤M ∧
    ∃(F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val),
    (∀a,f a 0=a.val ∧ (∀t∈Icc (-δ) δ,ContDiff ℝ ∞ (f a t) ∧ ⇑(F a t)=ᵐ[volX] f a t) ∧
      (∀(j:ℕ)(α:Fin j→Fin 3),ContinuousOn (fun p:ℝ×X=>frameJet b (f a p.1) p.2 α) (Icc (-δ) δ×ˢuniv)) ∧
      ∀t∈Ioo (-δ) δ,∀x,HasDerivAt (fun s=>f a s x) (physicalTransport b A g t (f a t) x) t) ∧
    (∀a c,∀t∈Icc (-δ) δ,‖F a t-F c t‖^2≤M*‖F a 0-F c 0‖^2) ∧ NativeDataContinuity b D δ F := by
  obtain ⟨δ,M,dp,dt,m0,F,f,W,sol,stability,dependence⟩:=constructed_symmetric_transport_solution b T ht D d0 A g a₀ Q cq off sa sg symA
  refine ⟨δ,M,dp,dt,m0,F,f,fun a=>?_,stability,dependence⟩
  obtain ⟨at0,_,z,hd,hi⟩:=sol a
  have cf(t:ℝ)(h:t∈Icc (-δ) δ):Continuous (f a t):=(z t h).1.continuous
  have rf(t:ℝ)(h:t∈Icc (-δ) δ):⇑(F a t)=ᵐ[volX] f a t:=(z t h).2.1
  obtain ⟨ct,cr⟩:=continuous_physical_rate b _ (F a) (f a) cf rf hi A g (fun d=>(sa d).continuous) sg.continuous
  exact ⟨at0,(fun t ti=>⟨(z t ti).1,rf t ti⟩),continuous_physical_frame_jets b _ (F a) (f a) cf rf hi,
    pointwise_time_derivative δ (F a) (W a) (f a) _ ct cr rf (fun t ti=>(z t ti).2.2) hd⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
