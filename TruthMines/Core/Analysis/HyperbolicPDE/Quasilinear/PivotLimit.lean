module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.PerturbedStability
/-! # The physical limit of genuinely nonlinear Friedrichs trajectories -/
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

set_option maxHeartbeats 800000 in
/-- Every genuine high Friedrichs trajectory with a shared H⁵ ceiling is a
perturbed trajectory for the actual unsmoothed operator, with one common slope
bound and squared residual ≤K ε². All these conclusions hold on the endpoints
also, without a derivative assumption on the unsmoothed right-hand side. -/
theorem controlled_friedrichs_path (b:OrthonormalBasis (Fin 3) ℝ X) (δ E:ℝ) (e0:0≤E)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀j,A j p=a₀ j) ∧ g p=0) (sa:∀j,ContDiff ℝ 1 (A j)) (sg:ContDiff ℝ 1 g):
    ∃B C:ℝ,0≤B ∧ 0≤C ∧ ∀N:ℕ,5≤N→∀(S:Piv→L[ℝ]Piv)
    (P:Piv→L[ℝ]Lp (EuclideanSpace ℝ (Option (Fin 3)×ι)) 2 volX)
    (gain:Lp ℝ 2 volX→L[ℝ]H^{((N+2:ℕ):ℝ)}(X)) (ε:ℝ),0≤ε→
    (∀z,‖S z‖≤‖z‖)→
    (∀(u v:Piv) (i:ι) (e:X) (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ∂_{e} (embed (coordinate i u):𝓢'(X,ℂ))=(embed (coordinate i v):𝓢'(X,ℂ))→
      ∂_{e} (embed (coordinate i (S u)):𝓢'(X,ℂ))=(embed (coordinate i (S v)):𝓢'(X,ℂ)))→
    (∀u i (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ‖coordinate i u-coordinate i (S u)‖≤ε*‖w‖)→
    (∀u i,physical (N+2) (gain (coordinate i u))=embed (coordinate i (S u)))→
    (∀u i,coordinate (none,i) (P u)=coordinate i (S u))→
    (∀u d i,(embed (coordinate (some d,i) (P u)):𝓢'(X,ℂ))=∂_{b d} (embed (coordinate i (S u)):𝓢'(X,ℂ)))→
    ∀(U G:ℝ→Piv) (H:ℝ→ι→H^{((N+2:ℕ):ℝ)}(X)),ContinuousOn U (Icc (-δ) δ)→
    (∀t,|t|≤δ→HasDerivAt U (S (G t)) t ∧ (⇑(G t)=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),P (U t) x)) ∧
      (∀i,physical (N+2) (H t i)=embed (coordinate i (U t))) ∧
      ∃f:X→Val,Continuous f ∧ ⇑(U t)=ᵐ[volX] f ∧ frameEnergy b f 5≤E)→
    IsPerturbedTransport b A g δ B (ε^2*C) U := by
  obtain ⟨B,b0,ceiling⟩:=base_pointwise_ceiling (ι:=ι) b E e0
  obtain ⟨C,c0,cons⟩:=friedrichs_velocity_consistency b δ E e0 A g a₀ Q cq off sa sg
  refine ⟨B,C,b0,c0,fun N n5 S P gain ε ep con comm approx lift val grad U G H cu h=>⟨cu,fun t tr=>?_⟩⟩
  obtain ⟨dt,raw,hu,f,cf,rf,eb⟩:=h t tr
  obtain ⟨sf,mf⟩:=physical_graph_of_high_lift b N (U t) (H t) f cf rf hu
  have low:=ceiling N n5 (U t) (H t) f cf rf hu eb
  obtain ⟨W,rw',err⟩:=cons S ε ep con comm approx N n5 t tr (U t) (G t) (P (U t)) (H t)
    (fun i=>gain (coordinate i (U t))) f cf rf hu (lift (U t)) (val (U t)) (grad (U t)) raw eb
  refine ⟨f,W,S (G t)-W,sf.of_le (by norm_cast;omega),rf,(fun x q hq a=>low x q (by omega) a),fun d=>?_,rw',?_,err⟩
  · simpa only [frameJet,iteratedFDeriv_one_apply] using mf 1 (by omega) (fun _:Fin 1=>d)
  · rwa [show W+(S (G t)-W)=S (G t) by abel]

/-- Quantitative pairwise squared L² gaps on a common parameter set give a
genuine uniform limit, not only Cauchyness at every point separately. -/
theorem physical_uniform_limit (I:Set ℝ) (U:ℕ→ℝ→Piv) (η:ℕ→ℝ) (K:ℝ) (k0:0≤K)
    (non:∀n,0≤η n) (van:Tendsto η atTop (nhds 0)) (cu:∀n,ContinuousOn (U n) I)
    (gap:∀n m,∀t∈I,‖U n t-U m t‖^2≤K*(η n+η m)):
    ∃F:ℝ→Piv,UniformCauchySeqOn U atTop I ∧ TendstoUniformlyOn U F atTop I ∧ ContinuousOn F I := by
  classical
  have c:UniformCauchySeqOn U atTop I:=by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε ep
    let d:=ε^2/(4*(K+1))
    have d0:0<d:=by dsimp [d];positivity
    obtain ⟨N,small⟩:=eventually_atTop.1 (van.eventually (gt_mem_nhds d0))
    refine ⟨N,fun n nh m mh t ti=>?_⟩
    rw [dist_eq_norm]
    have a:K*(η n+η m)≤(K+1)*(η n+η m):=mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (non n) (non m))
    have l:(K+1)*(η n+η m)<(K+1)*(d+d):=mul_lt_mul_of_pos_left (add_lt_add (small n nh) (small m mh)) (by linarith)
    have eq:(K+1)*(d+d)=ε^2/2:=by dsimp [d];field_simp;ring
    have s:‖U n t-U m t‖^2<ε^2:=(gap n m t ti).trans_lt ((a.trans_lt l).trans_le (by rw [eq];nlinarith [sq_nonneg ε]))
    nlinarith [norm_nonneg (U n t-U m t)]
  choose f lim using (fun t:I=>cauchySeq_tendsto_of_complete (c.cauchySeq t.property))
  let F:=fun t:ℝ=>if h:t∈I then f ⟨t,h⟩ else 0
  have pt:∀t∈I,Tendsto (fun n=>U n t) atTop (nhds (F t)):=fun t ht=>by simpa [F,ht] using lim ⟨t,ht⟩
  have un:=c.tendstoUniformlyOn_of_tendsto pt
  exact ⟨F,c,un,un.continuousOn (.of_forall cu)⟩

/-- Native high-frequency lifts and their actual physical derivative bounds
on every available order of one diagonal Friedrichs trajectory. -/
def HasStageGraph (b:OrthonormalBasis (Fin 3) ℝ X) (δ:ℝ) (cap:ℕ→ℝ≥0) (N:ℕ) (U:ℝ→Piv):Prop:=
  ∃H:ℝ→ι→H^{((N+2:ℕ):ℝ)}(X),(∀i,ContDiff ℝ 1 (fun s=>H s i)) ∧
  (∀t,|t|≤δ→∀i,physical (N+2) (H t i)=embed (coordinate i (U t))) ∧
  ∀j:ℕ,5+j+1≤N→∀t,|t|≤δ→∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧ SquareIntegrableJets b f N ∧ frameEnergy b f (5+j)≤cap j

set_option maxHeartbeats 1200000 in
/-- A single high-order ceiling works for the full approximating family for every
datum with prescribed high-order initial bounds. The lifetime and the vanishing
physical residual are independent even of those bounds. -/
theorem constructed_pivot_envelope (b:OrthonormalBasis (Fin 3) ℝ X) (T:ℝ≥0) (ht:0<T)
    (D:ℝ) (d0:0≤D) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀j,A j p=a₀ j) ∧ g p=0) (sa:∀j,ContDiff ℝ ∞ (A j)) (sg:ContDiff ℝ ∞ g)
    (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃δ B:ℝ,∃η:ℕ→ℝ,0<δ ∧ δ<(T:ℝ) ∧ 0≤B ∧ (∀n,0≤η n) ∧ Tendsto η atTop (nhds 0) ∧
    ∀profile : ℕ→ℝ, ∃cap:ℕ→ℝ≥0, (cap 0:ℝ)=D+3/4 ∧
    ∀f₀:X→Val,ContDiff ℝ ∞ f₀→HasCompactSupport f₀→frameEnergy b f₀ 5≤D→
    (∀j,frameEnergy b f₀ (5+j+1)≤profile j)→
    ∃(u₀:Piv) (U:ℕ→ℝ→Piv) (F:ℝ→Piv),⇑u₀=ᵐ[volX] f₀ ∧
      (∀n,U n 0=u₀ ∧ IsPerturbedTransport b A g δ B (η n) (U n) ∧ HasStageGraph b δ cap (n+6) (U n)) ∧
      UniformCauchySeqOn U atTop (Icc (-δ) δ) ∧ TendstoUniformlyOn U F atTop (Icc (-δ) δ) ∧
      ContinuousOn F (Icc (-δ) δ) ∧ F 0=u₀ := by
  classical
  obtain ⟨K₀,k0,build⟩:=smooth_data_uniform_friedrichs (ι:=ι) b
  obtain ⟨δ,dp,dt,base⟩:=build T ht D d0 A g a₀ Q cq off sa sg symA
  let E:=D+3/4
  have e0:0≤E:=by dsimp [E];linarith
  have sa1(d:Fin 3):ContDiff ℝ 1 (A d):=(sa d).of_le (by simp)
  have sg1:ContDiff ℝ 1 g:=sg.of_le (by simp)
  obtain ⟨B,C,b0,c0,good⟩:=controlled_friedrichs_path b δ E e0 A g a₀ Q cq off sa1 sg1
  obtain ⟨M,m0,stable⟩:=perturbed_stability_on_slab b δ B dp b0 A g a₀ Q cq off sa1 sg1 symA
  let ε:=fun n:ℕ=>K₀*(1/((n:ℝ)+1))
  let η:=fun n:ℕ=>(ε n)^2*C
  have ep(n:ℕ):0≤ε n:=by dsimp [ε];positivity
  have ηp(n:ℕ):0≤η n:=mul_nonneg (sq_nonneg _) c0
  have ev:Tendsto ε atTop (nhds 0):=by
    simpa [ε] using (tendsto_const_nhds (x:=K₀)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have ηv:Tendsto η atTop (nhds 0):=by simpa [η] using (ev.pow 2).mul (tendsto_const_nhds (x:=C))
  refine ⟨δ,B,η,dp,dt,b0,ηp,ηv,fun profile=>?_⟩
  obtain ⟨cap,cap0,start⟩:=base profile
  refine ⟨cap,cap0,fun f₀ sf hf low prof=>?_⟩
  let u₀: Piv := (sf.continuous.memLp_of_hasCompactSupport (p:=2) (μ:=volX) hf).toLp f₀
  have ru₀:⇑u₀=ᵐ[volX] f₀:=MemLp.coeFn_toLp _
  have stage(n:ℕ):∃u:ℝ→Piv,u 0=u₀ ∧ IsPerturbedTransport b A g δ B (η n) u ∧ HasStageGraph b δ cap (n+6) u:=by
    let N:=n+6
    let h:ℝ:=1/(((N+2:ℕ):ℝ)*((n:ℝ)+1))
    have hp:0<h:=by dsimp [h];positivity
    have eq:((N+2:ℕ):ℝ)*h*K₀=ε n:=by dsimp [h,ε];push_cast;field_simp
    obtain ⟨⟨S,P,gain,con,lp,pv,pd,er,comm⟩,run⟩:=start N (by dsimp [N];omega) h hp
    obtain ⟨v,_,rv,_,u,G,H,i0,ch,_,cu,_,act,higher⟩:=run f₀ sf hf low (fun j _=>prof j)
    have vi:v=u₀:=Lp.ext (rv.trans ru₀.symm)
    subst v
    refine ⟨u,i0,?_,H,ch,(fun t tr i=>(act t tr).2.2 i |>.1),higher⟩
    apply good N (by dsimp [N];omega) S P gain (ε n) (ep n) (fun z=>(con z).1) comm
      (fun z i w hw=>by rw [←eq];exact er z i w hw) lp pv pd u G H cu
    intro t tr
    obtain ⟨f,cf,rf,_,ef⟩:=higher 0 (by dsimp [N];omega) t tr
    refine ⟨(act t tr).1,(act t tr).2.1,(fun i=>((act t tr).2.2 i).1),f,cf.continuous,rf,?_⟩
    exact ef.trans_eq cap0
  choose U init pert native using stage
  have gap(n m:ℕ)(t:ℝ)(ti:t∈Icc (-δ) δ):‖U n t-U m t‖^2≤M*(η n+η m):=by
    simpa only [init n,init m,sub_self,norm_zero,zero_pow (by decide:2≠0),zero_add] using
      stable (U n) (U m) (η n) (η m) (ηp n) (ηp m) (pert n) (pert m) t (abs_le.2 ti)
  obtain ⟨F,uc,un,cf⟩:=physical_uniform_limit (Icc (-δ) δ) U η M m0 ηp ηv (fun n=>(pert n).1) gap
  have z:0∈Icc (-δ) δ:=⟨by linarith,dp.le⟩
  have oz:Tendsto (fun n=>U n 0) atTop (nhds u₀):=by simpa only [init] using (tendsto_const_nhds: Tendsto (fun _:ℕ=>u₀) atTop (nhds u₀))
  exact ⟨u₀,U,F,ru₀,(fun n=>⟨init n,pert n,native n⟩),uc,un,cf,tendsto_nhds_unique (un.tendsto_at z) oz⟩

set_option maxHeartbeats 1200000 in
/-- The genuine nonlinear Friedrichs sequence converges uniformly in the
physical Hilbert pivot on one closed interval. The interval, slope bound and
squared-velocity error sequence are uniform on the initial physical H⁵ ball.
No subsequences, preassigned limiting solution or compactness at infinity. -/
theorem constructed_common_pivot_limit (b:OrthonormalBasis (Fin 3) ℝ X) (T:ℝ≥0) (ht:0<T)
    (D:ℝ) (d0:0≤D) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀j,A j p=a₀ j) ∧ g p=0) (sa:∀j,ContDiff ℝ ∞ (A j)) (sg:ContDiff ℝ ∞ g)
    (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃δ B:ℝ,∃η:ℕ→ℝ,0<δ ∧ δ<(T:ℝ) ∧ 0≤B ∧ (∀n,0≤η n) ∧ Tendsto η atTop (nhds 0) ∧
    ∀f₀:X→Val,ContDiff ℝ ∞ f₀→HasCompactSupport f₀→frameEnergy b f₀ 5≤D→
    ∃(u₀:Piv) (cap:ℕ→ℝ≥0) (U:ℕ→ℝ→Piv) (F:ℝ→Piv),⇑u₀=ᵐ[volX] f₀ ∧ (cap 0:ℝ)=D+3/4 ∧
      (∀n,U n 0=u₀ ∧ IsPerturbedTransport b A g δ B (η n) (U n) ∧ HasStageGraph b δ cap (n+6) (U n)) ∧
      UniformCauchySeqOn U atTop (Icc (-δ) δ) ∧ TendstoUniformlyOn U F atTop (Icc (-δ) δ) ∧
      ContinuousOn F (Icc (-δ) δ) ∧ F 0=u₀ := by
  obtain ⟨δ,B,η,dp,dt,b0,ηp,ηv,find⟩ := constructed_pivot_envelope b T ht D d0 A g a₀ Q cq off sa sg symA
  refine ⟨δ,B,η,dp,dt,b0,ηp,ηv,fun f₀ sf hf low=>?_⟩
  obtain ⟨cap,cap0,build⟩ := find (fun j=>frameEnergy b f₀ (5+j+1))
  obtain ⟨u₀,U,F,rep,st,uc,un,cf,at0⟩ := build f₀ sf hf low (fun _=>le_rfl)
  exact ⟨u₀,cap,U,F,rep,cap0,st,uc,un,cf,at0⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
