module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.NativeLimit

/-! # The actual strong symmetric hyperbolic Cauchy evolution -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped Topology ContDiff SchwartzMap BesselPotentialSpace LineDeriv InnerProductSpace NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Piv" => Lp Val 2 volX

/-- Genuine spatial gradient on the H³ realization, seen as a bounded map
to real vector-valued L². Its output is the actual derivative of every continuous
representative, not a formal coordinate proxy. -/
theorem native_gradient_observer (b:OrthonormalBasis (Fin 3) ℝ X):
    ∃J:Fin 3→(ι→H^{((1+2:ℕ):ℝ)}(X))→L[ℝ]Piv,∀(u:Piv) (h:ι→H^{((1+2:ℕ):ℝ)}(X)) (f:X→Val),
      (∀i,physical (1+2) (h i)=embed (coordinate i u))→Continuous f→⇑u=ᵐ[volX] f→
      ∀d,⇑(J d h)=ᵐ[volX] fun x=>fderiv ℝ f x (b d) := by
  obtain ⟨J,ev⟩:=physical_jet_operators (ι:=ι) b 1 1 le_rfl
  let α:=fun d:Fin 3=>(⟨⟨1,by decide⟩,fun _=>d⟩:FrameIndex 3 1)
  refine ⟨fun d=>J (α d),fun u h f hr cf rf=>?_⟩
  obtain ⟨g,sg,rg,j⟩:=ev h u hr
  have eq:g=f:=(sg.continuous.ae_eq_iff_eq volX cf).1 (rg.symm.trans rf)
  subst g
  intro d
  simpa only [α,frameJet,iteratedFDeriv_one_apply] using (j (α d)).1

/-- Arbitrarily high compatible native Sobolev lifts of one pivot value yield a
single smooth spatial representative, not a choice of different functions with
each different differentiability order. -/
theorem smooth_spatial_pivot (b:OrthonormalBasis (Fin 3) ℝ X) (u:Piv)
    (high:∀k:ℕ,∀i:ι,∃z:H^{((k+2:ℕ):ℝ)}(X),physical (k+2) z=embed (coordinate i u)):
    ∃f:X→Val,ContDiff ℝ ∞ f ∧ ⇑u=ᵐ[volX] f := by
  choose z rz using high
  obtain ⟨f,sf,rf,_⟩:=native_vector_representative b 0 u (z 0) (rz 0)
  refine ⟨f,contDiff_infty.2 (fun k=>?_),rf⟩
  obtain ⟨v,vk,rv,_⟩:=native_vector_representative b k u (z k) (rz k)
  have eq:v=f:=(vk.continuous.ae_eq_iff_eq volX sf.continuous).1 (rv.symm.trans rf)
  rwa [←eq]

set_option maxHeartbeats 650000 in
/-- Identify the actual velocity at a comparison state in L². Control costs
one derivative of the difference (the bounded principal symbol), and only the
value difference in the lower order coefficient term. The slope ceiling is
needed only for the reference field, not the limiting field. -/
theorem physical_velocity_comparison (b:Fin 3→X)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0) (sa:∀d,ContDiff ℝ 1 (A d)) (sg:ContDiff ℝ 1 g) (B:ℝ) (b0:0≤B):
    ∃M L:ℝ,0≤M ∧ 0≤L ∧ ∀(t:ℝ)(u v G:Piv)(f h:X→Val) (Z:Fin 3→Piv),
      ContDiff ℝ 1 f→ContDiff ℝ 1 h→⇑u=ᵐ[volX] f→⇑v=ᵐ[volX] h→(∀d x,‖fderiv ℝ h x (b d)‖≤B)→
      (∀d,⇑(Z d)=ᵐ[volX] fun x=>fderiv ℝ f x (b d)-fderiv ℝ h x (b d))→
      ⇑G=ᵐ[volX] physicalTransport b A g t h→
      ∃W:Piv,⇑W=ᵐ[volX] physicalTransport b A g t f ∧ ‖W-G‖≤M*(∑d,‖Z d‖)+L*‖u-v‖ := by
  classical
  obtain ⟨L,l0,diff⟩:=physical_transport_difference b A g a₀ Q cq off sa sg B b0
  choose m mp bounded rest using (fun d=>compact_coefficient_global (A d) (sa d) (a₀ d) Q cq (fun p hp=>(off p hp).1 d))
  let M:=∑d,m d
  have m0:0≤M:=sum_nonneg fun d _=>mp d
  have bound(d:Fin 3)(p:((ℝ×X)×Val)):‖A d p‖≤M:=(bounded d p).trans (single_le_sum (s:=univ) (f:=m) (fun j _=>mp j) (mem_univ d))
  refine ⟨M,L,m0,l0,fun t u v G f h Z sf sh rf rh slope zr gr=>?_⟩
  obtain ⟨R,rb,split⟩:=diff t u v f h sf sh rf rh slope
  let a:=fun d:Fin 3=>A d ∘ coefficientPhase t f
  let z:=fun (d:Fin 3)(x:X)=>fderiv ℝ f x (b d)-fderiv ℝ h x (b d)
  have ca(d:Fin 3):Continuous (a d):=(sa d).continuous.comp ((continuous_const.prodMk continuous_id).prodMk sf.continuous)
  have cz(d:Fin 3):Continuous (z d):=((sf.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
    ((sh.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  obtain ⟨P,rp,_⟩:=bounded_principal_fluxes a ca M m0 (fun d x=>bound d _) Z z cz zr
  let W:=G+((∑d,P d)+R)
  have wr:⇑W=ᵐ[volX] physicalTransport b A g t f:=by
    filter_upwards [Lp.coeFn_add G ((∑d,P d)+R),Lp.coeFn_add (∑d,P d) R,Lp.coeFn_fun_finsetSum univ P,
      eventually_all.2 (fun d=>(rp d).1),gr,split] with x hw hp hs hh hg hx
    change (G+((∑d,P d)+R)) x=_
    rw [hw,Pi.add_apply,hp,Pi.add_apply,hs,hg];simp_rw [hh]
    change physicalTransport b A g t f x-physicalTransport b A g t h x=(∑d,a d x (z d x))+R x at hx
    rw [←hx];abel
  have small:‖∑d,P d‖≤M*(∑d,‖Z d‖):=by
    rw [mul_sum];exact (norm_sum_le _ _).trans (sum_le_sum fun d _=>(rp d).2)
  refine ⟨W,wr,?_⟩
  rw [show W-G=(∑d,P d)+R by dsimp only [W];abel]
  exact (norm_add_le _ _).trans (add_le_add small rb)

/-- Uniform convergence of all finite native coordinates is uniform convergence
in their actual finite product. This also covers an empty coordinate family. -/
theorem uniform_tuple_on {β γ:Type*} [PseudoMetricSpace γ] (I:Set β) {Z:ℕ→β→ι→γ} {z:β→ι→γ}
    (h:∀i,TendstoUniformlyOn (fun n t=>Z n t i) (fun t=>z t i) atTop I):
    TendstoUniformlyOn Z z atTop I := by
  classical
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε ep
  have ev:∀i:ι,∀ᶠn in atTop,∀t∈I,dist (z t i) (Z n t i)<ε:=fun i=>Metric.tendstoUniformlyOn_iff.1 (h i) ε ep
  filter_upwards [eventually_all.2 ev] with n hn
  exact fun t ti=>(dist_pi_lt_iff ep).2 (fun i=>hn i t ti)

/-- The compact time-slab loss estimate yields genuine uniform convergence of
the unsmoothed velocities, once the native first jets and pivot do converge. -/
private theorem uniform_velocity_of_bound (I:Set ℝ) (W:ℝ→Piv) (D:ℕ→ℝ→Piv)
    (Z:Fin 3→ℕ→ℝ→Piv) (z:Fin 3→ℝ→Piv) (U:ℕ→ℝ→Piv) (F:ℝ→Piv)
    (e:ℕ→ℝ) (M L:ℝ) (m0:0≤M) (l0:0≤L)
    (low:TendstoUniformlyOn U F atTop I) (jets:∀j,TendstoUniformlyOn (Z j) (z j) atTop I)
    (ev:Tendsto e atTop (nhds 0))
    (bound:∀n,∀t∈I,‖W t-D n t‖≤M*(∑j:Fin 3,‖z j t-Z j n t‖)+L*‖F t-U n t‖+e n):
    TendstoUniformlyOn D W atTop I := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε ep
  let θ:=ε/(2*(1+3*M+L))
  have th:0<θ:=by dsimp [θ];positivity
  have a:=Metric.tendstoUniformlyOn_iff.1 low θ th
  have b':∀j:Fin 3,∀ᶠn in atTop,∀t∈I,dist (z j t) (Z j n t)<θ:=fun j=>Metric.tendstoUniformlyOn_iff.1 (jets j) θ th
  filter_upwards [a,eventually_all.2 b',ev.eventually (gt_mem_nhds th)] with n h₁ h₂ h₃
  intro t ti
  rw [dist_eq_norm]
  have u:‖F t-U n t‖≤θ:=by simpa only [dist_eq_norm] using (h₁ t ti).le
  have zt: (∑j:Fin 3,‖z j t-Z j n t‖)≤3*θ:=by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s:=univ) (fun (j:Fin 3) _=>show ‖z j t-Z j n t‖≤θ by simpa only [dist_eq_norm] using (h₂ j t ti).le)
  have coarse:=add_le_add (add_le_add (mul_le_mul_of_nonneg_left zt m0) (mul_le_mul_of_nonneg_left u l0)) h₃.le
  have exact':M*(3*θ)+L*θ+θ=ε/2:=by dsimp [θ];field_simp;ring
  exact (bound n t ti).trans_lt (coarse.trans_lt (by rw [exact'];linarith))

set_option maxHeartbeats 1500000 in
/-- Passing to the actual equation: the physical pivot limit has a single smooth
spatial representative at each time, and its genuine strong time derivative is
given by the unsmoothed nonlinear transport velocity at all interior times. -/
theorem limiting_transport_equation (b:OrthonormalBasis (Fin 3) ℝ X) (δ B:ℝ) (b0:0≤B)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)
    (sa:∀d,ContDiff ℝ 1 (A d)) (sg:ContDiff ℝ 1 g) (cap:ℕ→ℝ≥0) (η:ℕ→ℝ)
    (ηp:∀n,0≤η n) (ηv:Tendsto η atTop (nhds 0)) (U:ℕ→ℝ→Piv) (F:ℝ→Piv)
    (pert:∀n,IsPerturbedTransport b A g δ B (η n) (U n)) (stage:∀n,HasStageGraph b δ cap (n+6) (U n))
    (uc:UniformCauchySeqOn U atTop (Icc (-δ) δ)) (un:TendstoUniformlyOn U F atTop (Icc (-δ) δ)):
    ∃(f:ℝ→X→Val)(W:ℝ→Piv),
      (∀t∈Icc (-δ) δ,ContDiff ℝ ∞ (f t) ∧ ⇑(F t)=ᵐ[volX] f t ∧ ⇑(W t)=ᵐ[volX] physicalTransport b A g t (f t)) ∧
      (∀t∈Ioo (-δ) δ,HasDerivAt F (W t) t) ∧
      TendstoUniformlyOn (fun n=>deriv (U (n+3))) W atTop (Icc (-δ) δ) := by
  classical
  let I:=Icc (-δ) δ
  have hs(t:ℝ)(ti:t∈I):∃f:X→Val,ContDiff ℝ ∞ f ∧ ⇑(F t)=ᵐ[volX] f:=by
    apply smooth_spatial_pivot b
    intro k i
    obtain ⟨_,w,_,_,_,_,wp⟩:=uniform_native_limit_all_orders b δ cap U F stage uc un (k+2) i
    exact ⟨w t,wp t ti⟩
  choose fI sI rI using (fun t:I=>hs t t.property)
  let f:=fun t:ℝ=>if ti:t∈I then fI ⟨t,ti⟩ else 0
  have sf(t:ℝ)(ti:t∈I):ContDiff ℝ ∞ (f t):=by simpa [f,ti] using sI ⟨t,ti⟩
  have rf(t:ℝ)(ti:t∈I):⇑(F t)=ᵐ[volX] f t:=by simpa [f,ti] using rI ⟨t,ti⟩
  choose lift w _ _ rp conv wp using (fun i:ι=>uniform_native_limit_all_orders b δ cap U F stage uc un 3 i)
  let V:=fun (n:ℕ)(t:ℝ)(i:ι)=>lift i n t
  let v:=fun (t:ℝ)(i:ι)=>w i t
  have vn:TendstoUniformlyOn V v atTop I:=uniform_tuple_on I conv
  obtain ⟨J,obs⟩:=native_gradient_observer (ι:=ι) b
  let Z:=fun (d:Fin 3)(n:ℕ)(t:ℝ)=>J d (V n t)
  let z:=fun (d:Fin 3)(t:ℝ)=>J d (v t)
  have gn(d:Fin 3):TendstoUniformlyOn (Z d) (z d) atTop I:=(J d).uniformContinuous.comp_tendstoUniformlyOn vn
  have rz(d:Fin 3)(t:ℝ)(ti:t∈I):⇑(z d t)=ᵐ[volX] fun x=>fderiv ℝ (f t) x (b d):=
    obs (F t) (v t) (f t) (fun i=>wp i t ti) (sf t ti).continuous (rf t ti) d
  obtain ⟨M,L,m0,l0,compare⟩:=physical_velocity_comparison (fun d=>b d) A g a₀ Q cq off sa sg B b0
  have pair(n:ℕ)(t:ℝ)(ti:t∈I):∃W:Piv,⇑W=ᵐ[volX] physicalTransport b A g t (f t) ∧
      ‖W-deriv (U (n+3)) t‖≤M*(∑d:Fin 3,‖z d t-Z d n t‖)+L*‖F t-U (n+3) t‖+Real.sqrt (η (n+3)):=by
    obtain ⟨h,G,R,sh,rh,lh,_,gr,dr,er⟩:=(pert (n+3)).2 t (abs_le.2 ti)
    have gh(d:Fin 3):⇑(Z d n t)=ᵐ[volX] fun x=>fderiv ℝ h x (b d):=
      obs (U (n+3) t) (V n t) h (fun i=>rp i n t ti) sh.continuous rh d
    have dz(d:Fin 3):⇑(z d t-Z d n t)=ᵐ[volX] fun x=>fderiv ℝ (f t) x (b d)-fderiv ℝ h x (b d):=by
      filter_upwards [Lp.coeFn_sub (z d t) (Z d n t),rz d t ti,gh d] with x e a q
      rw [e,Pi.sub_apply,a,q]
    have slope(d:Fin 3)(x:X):‖fderiv ℝ h x (b d)‖≤B:=by
      simpa only [frameJet,iteratedFDeriv_one_apply] using lh x 1 (by decide) (fun _:Fin 1=>d)
    obtain ⟨W,wr,small⟩:=compare t (F t) (U (n+3) t) G (f t) h (fun d=>z d t-Z d n t)
      ((sf t ti).of_le (by simp)) sh (rf t ti) rh slope dz gr
    have rr:‖R‖≤Real.sqrt (η (n+3)):=by nlinarith [Real.sq_sqrt (ηp (n+3)),Real.sqrt_nonneg (η (n+3)),norm_nonneg R]
    refine ⟨W,wr,?_⟩
    rw [dr.deriv,show W-(G+R)=(W-G)-R by abel]
    exact (norm_sub_le _ _).trans (add_le_add small rr)
  choose wI rW _ using (fun t:I=>pair 0 t t.property)
  let W:=fun t:ℝ=>if ti:t∈I then wI ⟨t,ti⟩ else 0
  have wr(t:ℝ)(ti:t∈I):⇑(W t)=ᵐ[volX] physicalTransport b A g t (f t):=by simpa [W,ti] using rW ⟨t,ti⟩
  have shift:Tendsto (fun n:ℕ=>n+3) atTop atTop:=tendsto_atTop.2 fun N=>eventually_atTop.2 ⟨N,fun n hn=>by omega⟩
  have low:TendstoUniformlyOn (fun n=>U (n+3)) F atTop I:=by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε ep
    exact shift.eventually (Metric.tendstoUniformlyOn_iff.1 un ε ep)
  have ev:Tendsto (fun n=>Real.sqrt (η (n+3))) atTop (nhds 0):=by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp (ηv.comp shift)
  have all':TendstoUniformlyOn (fun n=>deriv (U (n+3))) W atTop I:=by
    apply uniform_velocity_of_bound I W (fun n=>deriv (U (n+3))) Z z (fun n=>U (n+3)) F _ M L m0 l0 low gn ev
    intro n t ti
    obtain ⟨e,re,bound⟩:=pair n t ti
    have eq:e=W t:=Lp.ext (re.trans (wr t ti).symm)
    rwa [←eq]
  refine ⟨f,W,(fun t ti=>⟨sf t ti,rf t ti,wr t ti⟩),fun t ti=>?_,all'⟩
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (all'.mono Ioo_subset_Icc_self) (.of_forall fun n x hx=>?_)
    (fun x hx=>low.tendsto_at (Ioo_subset_Icc_self hx)) ti
  obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩:=(pert (n+3)).2 x (abs_le.2 (Ioo_subset_Icc_self hx))
  exact hd.differentiableAt.hasDerivAt


/-- Smooth compactly supported physical data in a prescribed H⁵ energy ball. -/
def SmoothCauchyBall (b:OrthonormalBasis (Fin 3) ℝ X) (D:ℝ):=
  {f:X→Val // ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ frameEnergy b f 5≤D}

private theorem interpolate_native_data (I : Set ℝ) (k : ℕ) (i : ι)
    (F : ℕ → ℝ → Piv) (f : ℝ → Piv) (conv : TendstoUniformlyOn F f atTop I)
    (v : ℕ → ℝ → H^{(k:ℝ)}(X)) (w : ℝ → H^{(k:ℝ)}(X))
    (hi : ℕ → ℝ → H^{((k+1:ℕ):ℝ)}(X)) (B:ℝ) (b0:0≤B)
    (hB : ∀ n t,t∈I→‖hi n t‖≤B)
    (rep : ∀ n t,t∈I→physical k (v n t)=embed (coordinate i (F n t)))
    (rep' : ∀ t,t∈I→physical k (w t)=embed (coordinate i (f t)))
    (high : ∀ n t,t∈I→physical (k+1) (hi n t)=embed (coordinate i (F n t))) :
    TendstoUniformlyOn v w atTop I := by
  let low:=fun n t=>liftRealZero (coordinate i (F n t))
  have lc:UniformCauchySeqOn low atTop I:=((liftRealZero.comp (coordinate i)).uniformContinuous).comp_uniformCauchySeqOn conv.uniformCauchySeqOn
  have ld (n : ℕ) (t : ℝ) (ti : t∈I) : (low n t).toDistr=(v n t).toDistr := by
    rw [←physical_toDistr 0 (low n t),←physical_toDistr k (v n t),rep n t ti]
    exact congrArg (fun q:Lp ℂ 2 volX=>(q:𝓢'(X,ℂ))) (physical_liftRealZero _)
  have hd (n : ℕ) (t : ℝ) (ti : t∈I) : (hi n t).toDistr=(v n t).toDistr := by
    rw [←physical_toDistr (k+1) (hi n t),←physical_toDistr k (v n t),high n t ti,rep n t ti]
  let Inv:=fun (s r q:ℝ)=>∀(lo:ℕ→ℝ→H^{s}(X))(mid:ℕ→ℝ→H^{r}(X))(up:ℕ→ℝ→H^{q}(X))(C:ℝ),0≤C→
    (∀n t,t∈I→‖up n t‖≤C)→(∀n t,t∈I→(lo n t).toDistr=(mid n t).toDistr)→
    (∀n t,t∈I→(up n t).toDistr=(mid n t).toDistr)→UniformCauchySeqOn lo atTop I→UniformCauchySeqOn mid atTop I
  have raw:Inv 0 (0+(k:ℝ)) (0+(k:ℝ)+1):=Friedrichs.uniformCauchy_intermediate (E:=X) (V:=ℂ) I 0 k
  have cal:Inv ((0:ℕ):ℝ) (k:ℝ) ((k+1:ℕ):ℝ):=by simpa only [Nat.cast_zero,Nat.cast_succ,zero_add] using raw
  have uc:=cal low v hi B b0 hB ld hd lc
  apply uc.tendstoUniformlyOn_of_tendsto
  intro t ti
  obtain ⟨z,hz⟩:=cauchySeq_tendsto_of_complete (uc.cauchySeq ti)
  have hz' := ((physical k).continuous.tendsto z).comp hz
  have hm := ((embed.comp (coordinate i)).continuous.tendsto (f t)).comp (conv.tendsto_at ti)
  have match' : physical k z = embed (coordinate i (f t)) :=
    tendsto_nhds_unique hz' (hm.congr fun n=>(rep n t ti).symm)
  have eqn:z=w t:=by
    apply BesselPotentialSpace.ext
    rw [←physical_toDistr k z,←physical_toDistr k (w t),match',rep' t ti]
  rwa [←eqn]

/-- All solutions from the same H⁵ ball have a common native H⁵ bound, even
when their higher initial derivatives are unbounded across the ball. -/
def UniformBaseControl (b:OrthonormalBasis (Fin 3) ℝ X) (D δ:ℝ) (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv):Prop :=
  ∃C:ℝ,0≤C ∧ ∀(a:SmoothCauchyBall (ι:=ι) b D) (i:ι),∃h:ℝ→H^{(5:ℝ)}(X),
    ContinuousOn h (Icc (-δ) δ) ∧ ∀t∈Icc (-δ) δ,
      physical 5 (h t)=embed (coordinate i (F a t)) ∧ ‖h t‖≤C

/-- The common physical solution map is stable in every native integer Sobolev
norm along data sequences with uniformly bounded spatial derivatives of every
fixed order and convergent actual L² data. The same solution map and closed
slab work for all orders, bounds and sequences. -/
structure NativeDataContinuity (b:OrthonormalBasis (Fin 3) ℝ X) (D δ:ℝ) (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) : Prop where
  lifts : ∀(a:SmoothCauchyBall (ι:=ι) b D) (k:ℕ) (i:ι),∃h:ℝ→H^{(k:ℝ)}(X),
    ContinuousOn h (Icc (-δ) δ) ∧ ∀t∈Icc (-δ) δ,physical k (h t)=embed (coordinate i (F a t))
  sequential : ∀ (a:ℕ→SmoothCauchyBall (ι:=ι) b D) (c:SmoothCauchyBall (ι:=ι) b D),
    Tendsto (fun n=>F (a n) 0) atTop (𝓝 (F c 0)) →
    (∀ j,∃B:ℝ,∀n,frameEnergy b (a n).val (5+j+1)≤B) →
    ∀ (k:ℕ) (i:ι) (v:ℕ→ℝ→H^{(k:ℝ)}(X)) (w:ℝ→H^{(k:ℝ)}(X)),
      (∀n t,t∈Icc (-δ) δ→physical k (v n t)=embed (coordinate i (F (a n) t))) →
      (∀t,t∈Icc (-δ) δ→physical k (w t)=embed (coordinate i (F c t))) →
      TendstoUniformlyOn v w atTop (Icc (-δ) δ)
  base : UniformBaseControl b D δ F

private theorem native_data_continuity (b:OrthonormalBasis (Fin 3) ℝ X) (D δ M:ℝ)
    (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (base:UniformBaseControl b D δ F)
    (stab:∀a c,∀t∈Icc (-δ) δ,‖F a t-F c t‖^2≤M*‖F a 0-F c 0‖^2)
    (upper:∀(profile:ℕ→ℝ)(k:ℕ),∃C:ℝ,0≤C ∧ ∀a:SmoothCauchyBall (ι:=ι) b D,
      (∀j,frameEnergy b a.val (5+j+1)≤profile j)→∀i:ι,∃h:ℝ→H^{(k:ℝ)}(X),
      ContinuousOn h (Icc (-δ) δ) ∧ ∀t∈Icc (-δ) δ,physical k (h t)=embed (coordinate i (F a t)) ∧ ‖h t‖≤C) :
    NativeDataContinuity b D δ F := by
  classical
  refine ⟨fun a k i=>?_,?_,base⟩
  · obtain ⟨_,_,go⟩:=upper (fun j=>frameEnergy b a.val (5+j+1)) k
    obtain ⟨h,ch,rep⟩:=go a (fun _=>le_rfl) i
    exact ⟨h,ch,fun t ti=>(rep t ti).1⟩
  intro a c init all k i v w rv rw'
  choose profile ep using all
  obtain ⟨C,c0,hc⟩:=upper profile (k+1)
  choose hi _ hh using (fun n=>hc (a n) (fun j=>ep j n) i)
  have conv:TendstoUniformlyOn (fun n=>F (a n)) (F c) atTop (Icc (-δ) δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε εp
    have tn:Tendsto (fun n=>M*‖F (a n) 0-F c 0‖^2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=M)).mul ((init.sub (tendsto_const_nhds (x:=F c 0))).norm.pow 2)
    filter_upwards [tn.eventually (gt_mem_nhds (sq_pos_of_pos εp))] with n small
    intro t ht
    rw [dist_eq_norm]
    have h := (stab (a n) c t ht).trans_lt small
    nlinarith [norm_nonneg (F (a n) t-F c t),norm_nonneg (F c t-F (a n) t),norm_sub_rev (F (a n) t) (F c t)]
  exact interpolate_native_data _ k i (fun n=>F (a n)) (F c) conv v w hi C c0
    (fun n t ti=>(hh n t ti).2) rv rw' (fun n t ti=>(hh n t ti).1)


set_option maxHeartbeats 1200000 in
/-- One solution map on one positive time slab for the entire physical H⁵ ball.
The actual unsmoothed differential equation holds strongly in real L² at every
interior time; solutions are smooth in space, continuous in every spatial
Sobolev norm, and the map is stable in every native Sobolev norm for bounded smooth data
sequences; it is Lipschitz in the physical L² pivot.
This statement concerns the globally localized symmetric first-order system;
it does not presuppose an unregularized solution or assert manifold/gauge
development. -/
theorem constructed_symmetric_transport_solution (b:OrthonormalBasis (Fin 3) ℝ X) (T:ℝ≥0) (ht:0<T)
    (D:ℝ) (d0:0≤D) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)
    (sa:∀d,ContDiff ℝ ∞ (A d)) (sg:ContDiff ℝ ∞ g) (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃δ M:ℝ,0<δ ∧ δ<(T:ℝ) ∧ 0≤M ∧
    ∃(F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val)
      (W:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv),
    (∀a,f a 0=a.val ∧ ContinuousOn (F a) (Icc (-δ) δ) ∧
      (∀t∈Icc (-δ) δ,ContDiff ℝ ∞ (f a t) ∧ ⇑(F a t)=ᵐ[volX] f a t ∧ ⇑(W a t)=ᵐ[volX] physicalTransport b A g t (f a t)) ∧
      (∀t∈Ioo (-δ) δ,HasDerivAt (F a) (W a t) t) ∧
      ∀(k:ℕ)(i:ι),∃h:ℝ→H^{(k:ℝ)}(X),ContinuousOn h (Icc (-δ) δ) ∧
        ∀t∈Icc (-δ) δ,physical k (h t)=embed (coordinate i (F a t))) ∧
    (∀a c,∀t∈Icc (-δ) δ,‖F a t-F c t‖^2≤M*‖F a 0-F c 0‖^2) ∧ NativeDataContinuity b D δ F := by
  classical
  obtain ⟨δ,B,η,dp,dt,b0,ηp,ηv,family⟩:=constructed_pivot_envelope b T ht D d0 A g a₀ Q cq off sa sg symA
  have one (a:SmoothCauchyBall (ι:=ι) b D):
      ∃(u₀:Piv) (cap:ℕ→ℝ≥0) (U:ℕ→ℝ→Piv) (F:ℝ→Piv),(cap 0:ℝ)=D+3/4 ∧ ⇑u₀=ᵐ[volX] a.val ∧
      (∀n,U n 0=u₀ ∧ IsPerturbedTransport b A g δ B (η n) (U n) ∧ HasStageGraph b δ cap (n+6) (U n)) ∧
      UniformCauchySeqOn U atTop (Icc (-δ) δ) ∧ TendstoUniformlyOn U F atTop (Icc (-δ) δ) ∧
      ContinuousOn F (Icc (-δ) δ) ∧ F 0=u₀ := by
    obtain ⟨cap,c0,build⟩:=family (fun j=>frameEnergy b a.val (5+j+1))
    obtain ⟨u₀,U,F,r,st,uc,un,cf,at0⟩:=build a.val a.property.1 a.property.2.1 a.property.2.2 (fun _=>le_rfl)
    exact ⟨u₀,cap,U,F,c0,r,st,uc,un,cf,at0⟩
  choose u₀ cap U F cap0 rep st uc un cf at0 using one
  have sa1(d:Fin 3):ContDiff ℝ 1 (A d):=(sa d).of_le (by simp)
  have sg1:ContDiff ℝ 1 g:=sg.of_le (by simp)
  choose f W cg eq _ using (fun a=>limiting_transport_equation b δ B b0 A g a₀ Q cq off sa1 sg1 (cap a)
    η ηp ηv (U a) (F a) (fun n=>(st a n).2.1) (fun n=>(st a n).2.2) (uc a) (un a))
  obtain ⟨M,m0,stable⟩:=perturbed_stability_on_slab b δ B dp b0 A g a₀ Q cq off sa1 sg1 symA
  have compare (V Z:ℕ→ℝ→Piv) (v z:ℝ→Piv) (v₀ z₀:Piv)
      (vs:∀n,V n 0=v₀ ∧ IsPerturbedTransport b A g δ B (η n) (V n))
      (zs:∀n,Z n 0=z₀ ∧ IsPerturbedTransport b A g δ B (η n) (Z n))
      (lv:TendstoUniformlyOn V v atTop (Icc (-δ) δ)) (lz:TendstoUniformlyOn Z z atTop (Icc (-δ) δ))
      (t:ℝ) (ti:t∈Icc (-δ) δ) : ‖v t-z t‖^2≤M*‖v₀-z₀‖^2 := by
    let d:=‖v₀-z₀‖^2
    have p:=((lv.tendsto_at ti).sub (lz.tendsto_at ti)).norm.pow 2
    have h:Tendsto (fun n:ℕ=>M*(d+η n+η n)) atTop (nhds (M*d)):=by
      simpa only [add_zero] using (tendsto_const_nhds (x:=M)).mul (((tendsto_const_nhds (x:=d)).add ηv).add ηv)
    apply le_of_tendsto_of_tendsto' p h
    intro n
    simpa only [(vs n).1,(zs n).1,d] using stable (V n) (Z n) (η n) (η n)
      (ηp n) (ηp n) (vs n).2 (zs n).2 t (abs_le.2 ti)
  have zero:0∈Icc (-δ) δ:=⟨by linarith,dp.le⟩
  have stability (a c:SmoothCauchyBall (ι:=ι) b D) (t:ℝ) (ti:t∈Icc (-δ) δ) : ‖F a t-F c t‖^2≤M*‖F a 0-F c 0‖^2 := by
    rw [at0,at0]
    exact compare _ _ _ _ _ _ (fun n=>⟨(st a n).1,(st a n).2.1⟩)
      (fun n=>⟨(st c n).1,(st c n).2.1⟩) (un a) (un c) t ti
  have upper : ∀(profile:ℕ→ℝ)(k:ℕ),∃C:ℝ,0≤C ∧ ∀a:SmoothCauchyBall (ι:=ι) b D,
      (∀j,frameEnergy b a.val (5+j+1)≤profile j)→∀i:ι,∃h:ℝ→H^{(k:ℝ)}(X),
      ContinuousOn h (Icc (-δ) δ) ∧ ∀t∈Icc (-δ) δ,
        physical k (h t)=embed (coordinate i (F a t)) ∧ ‖h t‖≤C := by
    intro profile k
    obtain ⟨cap',_,build⟩:=family profile
    obtain ⟨C,c0,estimate⟩:=uniform_native_limit_cap (ι:=ι) b cap' k
    refine ⟨C,c0,fun a prof i=>?_⟩
    obtain ⟨v₀,V,G,r,vs,vc,vg,_,_⟩:=build a.val a.property.1 a.property.2.1 a.property.2.2 prof
    have iz:v₀=u₀ a:=Lp.ext (r.trans (rep a).symm)
    obtain ⟨w,cw,control⟩:=estimate δ V G (fun n=>(vs n).2.2) vc vg i
    refine ⟨w,cw,fun t ti=>⟨?_,(control t ti).2⟩⟩
    have same:=compare V (U a) G (F a) v₀ (u₀ a) (fun n=>⟨(vs n).1,(vs n).2.1⟩)
      (fun n=>⟨(st a n).1,(st a n).2.1⟩) vg (un a) t ti
    have eqn:G t=F a t:=by
      rw [iz,sub_self,norm_zero,zero_pow (by decide:2 ≠ 0),mul_zero] at same
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (G t-F a t)]))
    rw [←eqn]
    exact (control t ti).1
  have base:UniformBaseControl b D δ F:=by
    let ceiling:ℝ≥0:=⟨D+3/4,by linarith⟩
    obtain ⟨C,c0,est⟩:=uniform_native_base_limit (ι:=ι) b ceiling
    refine ⟨C,c0,fun a=>est (cap a) (show (cap a 0:ℝ)≤D+3/4 from (cap0 a).le) δ (U a) (F a)
      (fun n=>(st a n).2.2) (uc a) (un a)⟩
  refine ⟨δ,M,dp,dt,m0,F,f,W,fun a=>⟨?_,cf a,cg a,eq a,?_⟩,stability,native_data_continuity b D δ M F base stability upper⟩
  · have ra:⇑(F a 0)=ᵐ[volX] a.val:=by rw [at0];exact rep a
    exact ((cg a 0 zero).1.continuous.ae_eq_iff_eq volX a.property.1.continuous).1 ((cg a 0 zero).2.1.symm.trans ra)
  · intro k i
    obtain ⟨_,h,_,ch,_,_,hr⟩:=uniform_native_limit_all_orders b δ (cap a) (U a) (F a) (fun n=>(st a n).2.2) (uc a) (un a) k i
    exact ⟨h,ch,hr⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
