module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SpacetimeJet
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
/-! # Joint spacetime regularity for smooth nonlinear symmetric systems -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap BesselPotentialSpace LineDeriv InnerProductSpace NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Piv" => Lp Val 2 volX

/-- A smooth finite-jet expression in an actual spatial field. Its symbol is
an ordinary smooth map on the genuine finite product of physical jet values. -/
def JetExpression (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val)
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q:ℝ→X→V):Prop:=
  ∃k:ℕ,∃σ:((ℝ×X)×(FrameIndex 3 k→Val))→V,ContDiff ℝ ∞ σ ∧
    ∀t∈I,∀x,q t x=σ ((t,x),StateJet b k (f t) x)

/-- Every spatial derivative of a smooth genuine finite-jet expression is
itself such an expression. The order rises by just one per derivative. -/
theorem JetExpression.all_frame_jets {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val) (sf:∀t∈I,ContDiff ℝ ∞ (f t))
    (q:ℝ→X→V) (h:JetExpression b I f q) (sq:∀t∈I,ContDiff ℝ ∞ (q t))
    (j:ℕ) (a:Fin j→Fin 3):JetExpression b I f (fun t x=>frameJet b (q t) x a) := by
  obtain ⟨k,σ,sσ,ev⟩:=h
  let S:SpatialSymbol ι k V:=⟨σ,sσ⟩
  have r:S.Reads b I f q:=ev
  exact ⟨k+j,(S.word b j a).eval,(S.word b j a).smooth,r.word sf sq j a⟩

theorem JetExpression.joint {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val) (q:ℝ→X→V) (h:JetExpression b I f q)
    (n:ℕ) (reg:∀(j:ℕ)(a:Fin j→Fin 3),ContDiffOn ℝ n (fun p:ℝ×X=>frameJet b (f p.1) p.2 a) (I×ˢuniv)):
    ContDiffOn ℝ n (fun p:ℝ×X=>q p.1 p.2) (I×ˢuniv) := by
  obtain ⟨k,σ,sσ,ev⟩:=h
  have input:ContDiffOn ℝ n (fun p:ℝ×X=>(p,StateJet b k (f p.1) p.2)) (I×ˢuniv):=
    contDiffOn_id.prodMk (contDiffOn_pi.2 (fun α=>reg _ α.2))
  exact ((sσ.of_le (by simp)).comp_contDiffOn input).congr (fun p hp=>ev p.1 hp.1 p.2)

/-- The unclipped physical transport symbol itself reads precisely a first
jet. Its successive prolongations therefore retain all nonlinear coefficient
and source terms rather than assuming regularity of the time derivative. -/
theorem physical_velocity_jet_expression (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (sa:∀d,ContDiff ℝ ∞ (A d)) (sg:ContDiff ℝ ∞ g):JetExpression b I f (fun t=>physicalTransport b A g t (f t)) := by
  let S:=SpatialSymbol.velocity A g sa sg
  exact ⟨1,S.eval,S.smooth,SpatialSymbol.velocity_reads A g sa sg b I f⟩

/-- Uniform directional difference quotients on a compact time slab. Only
joint continuity of the actual spatial derivative is used for the convergence. -/
private theorem uniform_directional_quotient {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I:Set ℝ) (cI:IsCompact I) (f:ℝ→X→V) (e x:X) (en:‖e‖≤1)
    (sf:∀t∈I,Differentiable ℝ (f t))
    (cj:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (f p.1) p.2 e) (I×ˢuniv)):
    let r:=fun n:ℕ=>1/((n:ℝ)+1)
    TendstoUniformlyOn (fun n t=>(r n)⁻¹ • (f t (x+r n • e)-f t x)) (fun t=>fderiv ℝ (f t) x e) atTop I := by
  intro r
  let K:=I×ˢMetric.closedBall x 1
  have uc:UniformContinuousOn (fun p:ℝ×X=>fderiv ℝ (f p.1) p.2 e) K:=
    (cI.prod (isCompact_closedBall x 1)).uniformContinuousOn_of_continuous (cj.mono (fun _ hp=>⟨hp.1,mem_univ _⟩))
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε ep
  obtain ⟨δ,dp,near⟩:=Metric.uniformContinuousOn_iff.1 uc (ε/2) (by linarith)
  have ev:∀ᶠn in atTop,r n<min 1 δ:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds (lt_min zero_lt_one dp))
  filter_upwards [ev] with n small
  intro t ti
  have rp:0<r n:=by dsimp [r];positivity
  let v:=fderiv ℝ (f t) x e
  let G:=fun s:ℝ=>f t (x+s•e)-s•v
  have der(s:ℝ):HasDerivAt G (fderiv ℝ (f t) (x+s•e) e-v) s:=by
    have line:HasDerivAt (fun u:ℝ=>x+u•e) e s:=by
      have z:HasDerivAt (fun u:ℝ=>x+u•e) (0+(1:ℝ)•e) s:=(hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const e)
      simpa only [one_smul,zero_add] using z
    have lin:HasDerivAt (fun u:ℝ=>u•v) v s:=by simpa using (hasDerivAt_id s).smul_const v
    exact (((sf t ti _).hasFDerivAt.comp_hasDerivAt s line).sub lin)
  have bn(s:ℝ)(si:s∈Ico 0 (r n)):‖fderiv ℝ (f t) (x+s•e) e-v‖≤ε/2:=by
    have nearx:dist (x+s•e) x≤s:=by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg si.1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left en si.1
    have h₁:dist (x+s•e) x<1:=nearx.trans_lt (si.2.trans (lt_min_iff.1 small).1)
    have h₂:dist (t,x+s•e) (t,x)<δ:=by simpa [Prod.dist_eq] using nearx.trans_lt (si.2.trans (lt_min_iff.1 small).2)
    have z:=near (t,x+s•e) (show (t,x+s•e)∈K from ⟨ti,h₁.le⟩) (t,x) (show (t,x)∈K from ⟨ti,Metric.mem_closedBall_self zero_le_one⟩) h₂
    simpa only [dist_eq_norm,v] using z.le
  have bd:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=r n) (fun s _=>(der s).hasDerivWithinAt) bn (r n) ⟨rp.le,le_rfl⟩
  let Δ:=(r n)⁻¹ • (f t (x+r n•e)-f t x)-v
  have id:r n•Δ=G (r n)-G 0:=by
    dsimp only [Δ,G];rw [smul_sub,smul_smul,mul_inv_cancel₀ rp.ne',one_smul,zero_smul,add_zero,zero_smul,sub_zero];abel
  have eq:r n*‖Δ‖=‖G (r n)-G 0‖:=by rw [←id,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  have l:‖Δ‖≤ε/2:=by
    have bd':r n*‖Δ‖≤r n*(ε/2):=calc
      _=‖G (r n)-G 0‖:=eq
      _≤(ε/2)*(r n-0):=bd
      _=_:=by rw [sub_zero,mul_comm]
    exact le_of_not_gt (fun h=>(not_lt_of_ge bd') (mul_lt_mul_of_pos_left h rp))
  rw [dist_eq_norm,norm_sub_rev]
  exact l.trans_lt (by linarith)

/-- Exchange one true spatial derivative with a true pointwise time
derivative, by differentiating spatial difference quotients uniformly in time.
No mixed derivative or joint C² premise is needed. -/
private theorem commute_time_direction {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (δ:ℝ) (f q:ℝ→X→V) (e:X) (en:‖e‖≤1)
    (sf:∀t∈Icc (-δ) δ,Differentiable ℝ (f t)) (sq:∀t∈Icc (-δ) δ,Differentiable ℝ (q t))
    (cf:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (f p.1) p.2 e) (Icc (-δ) δ×ˢuniv))
    (cq:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (q p.1) p.2 e) (Icc (-δ) δ×ˢuniv))
    (dt:∀t∈Ioo (-δ) δ,∀x,HasDerivAt (fun s=>f s x) (q t x) t):
    ∀t∈Ioo (-δ) δ,∀x,HasDerivAt (fun s=>fderiv ℝ (f s) x e) (fderiv ℝ (q t) x e) t := by
  intro t ti x
  let r:=fun n:ℕ=>1/((n:ℝ)+1)
  have u:=uniform_directional_quotient _ isCompact_Icc f e x en sf cf
  have w:=uniform_directional_quotient _ isCompact_Icc q e x en sq cq
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (w.mono Ioo_subset_Icc_self)
    (.of_forall fun n s si=>?_) (fun s si=>u.tendsto_at (Ioo_subset_Icc_self si)) ti
  exact ((dt s si (x+r n•e)).sub (dt s si x)).const_smul ((r n)⁻¹)

private theorem JetExpression.spatial {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val) (q:ℝ→X→V) (h:JetExpression b I f q)
    (sf:∀t∈I,ContDiff ℝ ∞ (f t)):∀t∈I,ContDiff ℝ ∞ (q t) := by
  obtain ⟨k,σ,sσ,ev⟩:=h
  intro t ti
  let C:=fun x:X=>((t,x),StateJet b k (f t) x)
  have hc:ContDiff ℝ ∞ C:=(contDiff_const.prodMk contDiff_id).prodMk
    (contDiff_pi.2 (fun α=>SpatialSymbol.frame_smooth b (f t) (sf t ti) α.2))
  have same:q t=σ ∘ C:=funext (ev t ti)
  rw [same];exact sσ.comp hc

/-- Joint one-order regularity from the true time derivative and the true
spatial derivatives on an open slab. The spatial basis determines the full
continuous linear partial derivative; Mathlib assembles the two partials. -/
private theorem joint_successor {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (oI:IsOpen I) (n:ℕ) (u q:ℝ→X→V)
    (su:∀t∈I,Differentiable ℝ (u t)) (tu:∀t∈I,∀x,HasDerivAt (fun s=>u s x) (q t x) t)
    (qt:ContDiffOn ℝ n (fun p:ℝ×X=>q p.1 p.2) (I×ˢuniv))
    (st:∀j:Fin 3,ContDiffOn ℝ n (fun p:ℝ×X=>fderiv ℝ (u p.1) p.2 (b j)) (I×ˢuniv)):
    ContDiffOn ℝ (n+1:ℕ) (fun p:ℝ×X=>u p.1 p.2) (I×ˢuniv) := by
  let S:=I×ˢ(univ:Set X)
  have op:IsOpen S:=oI.prod isOpen_univ
  let d₁:=fun (t:ℝ)(x:X)=>(ContinuousLinearMap.id ℝ ℝ).smulRight (q t x)
  let d₂:=fun (t:ℝ)(x:X)=>fderiv ℝ (u t) x
  have c₁:ContDiffOn ℝ n (fun p:ℝ×X=>d₁ p.1 p.2) S:=contDiffOn_const.smulRight qt
  have app(y:X):ContDiffOn ℝ n (fun p:ℝ×X=>d₂ p.1 p.2 y) S:=by
    have l:ContDiffOn ℝ n (fun p:ℝ×X=>∑j:Fin 3,(b.repr y j) • (d₂ p.1 p.2 (b j))) S:=
      ContDiffOn.sum (fun j _=>contDiffOn_const.smul (st j))
    apply l.congr
    intro p _
    calc
      d₂ p.1 p.2 y=d₂ p.1 p.2 (∑j:Fin 3,(b.repr y j)•b j):=congrArg (d₂ p.1 p.2) (b.sum_repr y).symm
      _=_:=by simp
  have c₂:ContDiffOn ℝ n (fun p:ℝ×X=>d₂ p.1 p.2) S:=contDiffOn_clm_apply.2 app
  have D(p:ℝ×X)(hp:p∈S):HasFDerivAt (fun z:ℝ×X=>u z.1 z.2) ((d₁ p.1 p.2).coprod (d₂ p.1 p.2)) p:=by
    apply (hasStrictFDerivAt_uncurry_coprod (u:=p) (f:=u) (f₁:=d₁) (f₂:=d₂) ?_ ?_
      (c₁.continuousOn.continuousAt (op.mem_nhds hp)) (c₂.continuousOn.continuousAt (op.mem_nhds hp))).hasFDerivAt
    · filter_upwards [op.mem_nhds hp] with z hz
      exact (tu z.1 hz.1 z.2).hasFDerivAt
    · filter_upwards [op.mem_nhds hp] with z hz
      exact (su z.1 hz.1 z.2).hasFDerivAt
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
  refine ⟨fun p hp=>(D p hp).hasFDerivWithinAt.differentiableWithinAt,by simp,contDiffOn_clm_apply.2 (fun y=>?_)⟩
  have ck:ContDiffOn ℝ n (fun p:ℝ×X=>y.1•q p.1 p.2+d₂ p.1 p.2 y.2) S:=(contDiffOn_const.smul qt).add (app y.2)
  exact ck.congr (fun p hp=>by rw [(D p hp).fderiv];rfl)

set_option maxHeartbeats 1100000 in
/-- A physical evolution with smooth spatial fibers and jointly continuous
spatial jets becomes jointly smooth when its actual time velocity is a smooth
finite-jet expression. All mixed time/space derivatives are obtained, not
postulated: first exchange each spatial derivative with time, then bootstrap
both partial derivatives of each spatial jet simultaneously. -/
theorem smooth_finite_jet_evolution (b:OrthonormalBasis (Fin 3) ℝ X) (δ:ℝ) (f q:ℝ→X→Val)
    (sf:∀t∈Icc (-δ) δ,ContDiff ℝ ∞ (f t))
    (reg:∀(j:ℕ)(a:Fin j→Fin 3),ContinuousOn (fun p:ℝ×X=>frameJet b (f p.1) p.2 a) (Icc (-δ) δ×ˢuniv))
    (expr:JetExpression b (Icc (-δ) δ) f q) (dt:∀t∈Ioo (-δ) δ,∀x,HasDerivAt (fun s=>f s x) (q t x) t):
    ContDiffOn ℝ ∞ (fun p:ℝ×X=>f p.1 p.2) (Ioo (-δ) δ×ˢuniv) ∧
    ∀(j:ℕ)(a:Fin j→Fin 3),∀t∈Ioo (-δ) δ,∀x,
      HasDerivAt (fun s=>frameJet b (f s) x a) (frameJet b (q t) x a) t := by
  let I:=Icc (-δ) δ
  let J:=Ioo (-δ) δ
  have sub:J⊆I:=Ioo_subset_Icc_self
  have sq:=JetExpression.spatial b I f q expr sf
  have qclosed(j:ℕ)(a:Fin j→Fin 3):JetExpression b I f (fun t x=>frameJet b (q t) x a):=
    JetExpression.all_frame_jets b I f sf q expr sq j a
  have qopen(j:ℕ)(a:Fin j→Fin 3):JetExpression b J f (fun t x=>frameJet b (q t) x a):=by
    obtain ⟨k,σ,sσ,ev⟩:=qclosed j a
    exact ⟨k,σ,sσ,fun t ti=>ev t (sub ti)⟩
  have regq(j:ℕ)(a:Fin j→Fin 3):ContinuousOn (fun p:ℝ×X=>frameJet b (q p.1) p.2 a) (I×ˢuniv):=
    (JetExpression.joint b I f _ (qclosed j a) 0 (fun j a=>contDiffOn_zero.2 (reg j a))).continuousOn
  have tj(j:ℕ)(a:Fin j→Fin 3):∀t∈J,∀x,HasDerivAt (fun s=>frameJet b (f s) x a) (frameJet b (q t) x a) t:=by
    induction j with
    | zero => simpa only [frameJet,iteratedFDeriv_zero_apply] using dt
    | succ j ih =>
      let v:=Fin.init a
      let d:=a (Fin.last j)
      have ret (g:ℝ→X→Val)(sg:∀t∈I,ContDiff ℝ ∞ (g t)) (t:ℝ)(ti:t∈I)(x:X):
          fderiv ℝ (fun y=>frameJet b (g t) y v) x (b d)=frameJet b (g t) x a:=by
        simpa only [v,d,Fin.snoc_init_self] using SpatialSymbol.frame_dir b (g t) (sg t ti) v d x
      have hf:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (fun y=>frameJet b (f p.1) y v) p.2 (b d)) (I×ˢuniv):=
        (reg _ a).congr (fun p hp=>ret f sf p.1 hp.1 p.2)
      have hq:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (fun y=>frameJet b (q p.1) y v) p.2 (b d)) (I×ˢuniv):=
        (regq _ a).congr (fun p hp=>ret q sq p.1 hp.1 p.2)
      have calc':=commute_time_direction δ (fun s y=>frameJet b (f s) y v) (fun s y=>frameJet b (q s) y v) (b d)
        (by simp) (fun t ti=>(SpatialSymbol.frame_smooth b (f t) (sf t ti) v).differentiable (by simp))
        (fun t ti=>(SpatialSymbol.frame_smooth b (q t) (sq t ti) v).differentiable (by simp)) hf hq (ih v)
      intro t ti x
      rw [←ret q sq t (sub ti) x]
      apply (calc' t ti x).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ti] with s si
      exact (ret f sf s (sub si) x).symm
  have all'(n:ℕ):∀(j:ℕ)(a:Fin j→Fin 3),ContDiffOn ℝ n (fun p:ℝ×X=>frameJet b (f p.1) p.2 a) (J×ˢuniv):=by
    induction n with
    | zero => exact fun j a=>contDiffOn_zero.2 ((reg j a).mono fun _ hp=>⟨sub hp.1,hp.2⟩)
    | succ n ih =>
      intro j a
      exact joint_successor b J isOpen_Ioo n (fun t x=>frameJet b (f t) x a) (fun t x=>frameJet b (q t) x a)
        (fun t ti=>(SpatialSymbol.frame_smooth b (f t) (sf t (sub ti)) a).differentiable (by simp)) (tj j a)
        (JetExpression.joint b J f _ (qopen j a) n ih) (fun d=>(ih (j+1) (Fin.snoc a d)).congr
          (fun p hp=>SpatialSymbol.frame_dir b (f p.1) (sf p.1 (sub hp.1)) a d p.2))
  refine ⟨?_,tj⟩
  apply contDiffOn_infty.2
  intro n
  simpa only [frameJet,iteratedFDeriv_zero_apply] using all' n 0 (fun i=>Fin.elim0 i)

/-- Smooth continuous dependence of the actual common-slab solution map:
all genuine mixed spacetime Fréchet derivatives converge locally uniformly.
The sequence criterion is stated on bounded smooth data, with no
regularity or proximity assumption on the unknown solutions. -/
def SmoothSlabDataDependence (b:OrthonormalBasis (Fin 3) ℝ X) (D δ:ℝ)
    (F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val):Prop:=
  ∀(s:ℕ→SmoothCauchyBall (ι:=ι) b D) (c:SmoothCauchyBall (ι:=ι) b D),
  Tendsto (fun m=>F (s m) 0) atTop (nhds (F c 0)) →
  (∀j,∃B:ℝ,∀m,frameEnergy b (s m).val (5+j+1)≤B) → ∀n:ℕ,
  TendstoLocallyUniformlyOn (fun m=>iteratedFDeriv ℝ n (fun p:ℝ×X=>f (s m) p.1 p.2))
    (iteratedFDeriv ℝ n (fun p:ℝ×X=>f c p.1 p.2)) atTop (Ioo (-δ) δ×ˢ(Set.univ:Set X))

/-- Unconditional smooth local-time existence for the genuinely nonlinear
Euclidean symmetric system: one actual jointly C∞ spacetime solution map
on one common slab for a whole H⁵ initial ball. -/
theorem constructed_smooth_symmetric_system (b:OrthonormalBasis (Fin 3) ℝ X) (T:ℝ≥0) (ht:0<T)
    (D:ℝ) (d0:0≤D) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)
    (sa:∀d,ContDiff ℝ ∞ (A d)) (sg:ContDiff ℝ ∞ g) (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃δ M:ℝ,0<δ ∧ δ<(T:ℝ) ∧ 0≤M ∧
    ∃(F:SmoothCauchyBall (ι:=ι) b D→ℝ→Piv) (f:SmoothCauchyBall (ι:=ι) b D→ℝ→X→Val),
    (∀a,f a 0=a.val ∧ (∀t∈Icc (-δ) δ,ContDiff ℝ ∞ (f a t) ∧ ⇑(F a t)=ᵐ[volX] f a t) ∧
      ContDiffOn ℝ ∞ (fun p:ℝ×X=>f a p.1 p.2) (Ioo (-δ) δ×ˢuniv) ∧
      ∀t∈Ioo (-δ) δ,∀x,HasDerivAt (fun s=>f a s x) (physicalTransport b A g t (f a t) x) t) ∧
    (∀a c,∀t∈Icc (-δ) δ,‖F a t-F c t‖^2≤M*‖F a 0-F c 0‖^2) ∧ NativeDataContinuity b D δ F ∧ SmoothSlabDataDependence b D δ F f := by
  obtain ⟨δ,M,dp,dt,m0,F,f,sol,stability,dependence⟩:=constructed_pointwise_symmetric_system b T ht D d0 A g a₀ Q cq off sa sg symA
  let J:=Ioo (-δ) δ
  have sf (a:SmoothCauchyBall (ι:=ι) b D) (t:ℝ) (ti:t∈Icc (-δ) δ):ContDiff ℝ ∞ (f a t):=((sol a).2.1 t ti).1
  have boot (a:SmoothCauchyBall (ι:=ι) b D):=smooth_finite_jet_evolution b δ (f a) _ (sf a) (sol a).2.2.1
    (physical_velocity_jet_expression b _ (f a) A g sa sg) (sol a).2.2.2
  refine ⟨δ,M,dp,dt,m0,F,f,(fun a=>⟨(sol a).1,(sol a).2.1,(boot a).1,(sol a).2.2.2⟩),stability,dependence,?_⟩
  intro s c init upper n
  let R:=SpatialSymbol.velocity A g sa sg
  have ev (a:SmoothCauchyBall (ι:=ι) b D):SpatialSymbol.Evolves b J (f a) R:=by
    intro j d t ti x
    have law:=SpatialSymbol.velocity_reads A g sa sg b J (f a)
    have sq:=JetExpression.spatial b J (f a) _ (physical_velocity_jet_expression b J (f a) A g sa sg)
      (fun t ti=>sf a t (Ioo_subset_Icc_self ti))
    have rep:=law.word (fun t ti=>sf a t (Ioo_subset_Icc_self ti)) sq j d t ti x
    exact rep ▸ (boot a).2 j d t ti x
  have subset:J×ˢ(Set.univ:Set X) ⊆ Icc (-δ) δ×ˢ(Set.univ:Set X):=fun _ hp=>⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  apply SpatialSymbol.spacetime_jet_convergence b J isOpen_Ioo f s c R ev
    (fun a t ti=>sf a t (Ioo_subset_Icc_self ti)) (fun a=>(boot a).1) (fun j d=>((sol c).2.2.1 j d).mono subset) _ n
  intro j d
  exact (uniform_physical_frame_jets b D δ F f (fun a t ti=>(sf a t ti).continuous)
    (fun a t ti=>((sol a).2.1 t ti).2) dependence s c init upper j d).mono subset

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
