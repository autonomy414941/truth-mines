module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.PivotLimit
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.ScaleConvergence

/-! # Convergence on the full native Sobolev scale -/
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

set_option maxHeartbeats 700000 in
/-- The bound for native high-frequency coordinates is fixed by the energy
envelope and works for every diagonal trajectory, not just one chosen path. -/
theorem native_family_tail_paths_below (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ) (ceiling:ℝ≥0):
    ∃B:ℝ,0≤B ∧ ∀(cap:ℕ→ℝ≥0),cap k≤ceiling→∀(δ:ℝ) (U:ℕ→ℝ→Piv), (∀n,HasStageGraph b δ cap (n+6) (U n))→∀n:ℕ,∀i:ι,∃V:ℝ→H^{((5+k:ℕ):ℝ)}(X),Continuous V ∧
      ∀t∈Icc (-δ) δ,physical (5+k) (V t)=embed (coordinate i (U (n+k) t)) ∧ ‖V t‖≤B := by
  classical
  obtain ⟨C,c0,can⟩:=native_energy_cap_of_physical_jets (ι:=ι) b (5+k)
  have non:0≤C*(ceiling:ℝ):=mul_nonneg c0 ceiling.property
  refine ⟨Real.sqrt (C*(ceiling:ℝ)),Real.sqrt_nonneg _,fun cap fit δ U stage n i=>?_⟩
  let N:=n+k+6
  obtain ⟨H,ch,ph,high⟩:=stage (n+k)
  obtain ⟨L,down⟩:=lower_native_physical (N+2) (5+k) (by dsimp [N];omega)
  refine ⟨fun t=>L (H t i),L.continuous.comp (ch i).continuous,fun t ti=>?_⟩
  have tr:|t|≤δ:=abs_le.2 ti
  have hr(j:ι):physical (N+2) (H t j)=embed (coordinate j (U (n+k) t)):=ph t tr j
  obtain ⟨f,sf,rf,jets,ef⟩:=high k (by omega) t tr
  obtain ⟨v,rp,bound⟩:=can (U (n+k) t) f (sf.of_le (by norm_cast;omega)) rf
    (fun q hq a=>jets q (by dsimp [N];omega) a)
  have eq:L (H t i)=v i:=by
    apply BesselPotentialSpace.ext
    rw [←physical_toDistr (5+k) (L (H t i)),←physical_toDistr (5+k) (v i),down,hr,rp]
  have single:‖v i‖^2≤∑j,‖v j‖^2:=single_le_sum (f:=fun j:ι=>‖v j‖^2) (fun _ _=>sq_nonneg _) (mem_univ i)
  have small:=single.trans (bound.trans (mul_le_mul_of_nonneg_left (ef.trans (show (cap k:ℝ)≤(ceiling:ℝ) from fit)) c0))
  refine ⟨(down _).trans (hr i),?_⟩
  change ‖L (H t i)‖≤_
  rw [eq]
  nlinarith [Real.sq_sqrt non,Real.sqrt_nonneg (C*(ceiling:ℝ)),norm_nonneg (v i)]

/-- Native tail control with the chosen family ceiling. -/
theorem native_family_tail_paths (b:OrthonormalBasis (Fin 3) ℝ X) (cap:ℕ→ℝ≥0) (k:ℕ):
    ∃B:ℝ,0≤B ∧ ∀(δ:ℝ) (U:ℕ→ℝ→Piv), (∀n,HasStageGraph b δ cap (n+6) (U n))→∀n:ℕ,∀i:ι,∃V:ℝ→H^{((5+k:ℕ):ℝ)}(X),Continuous V ∧
      ∀t∈Icc (-δ) δ,physical (5+k) (V t)=embed (coordinate i (U (n+k) t)) ∧ ‖V t‖≤B := by
  obtain ⟨C,c0,go⟩:=native_family_tail_paths_below (ι:=ι) b k (cap k)
  exact ⟨C,c0,go cap le_rfl⟩

set_option maxHeartbeats 700000 in
/-- A common high-order physical derivative bound gives a uniform bound on the
continuous native coordinate paths of every sufficiently late stage. -/
theorem native_tail_paths (b:OrthonormalBasis (Fin 3) ℝ X) (δ:ℝ) (cap:ℕ→ℝ≥0) (U:ℕ→ℝ→Piv)
    (stage:∀n,HasStageGraph b δ cap (n+6) (U n)) (k:ℕ):
    ∃B:ℝ,0≤B ∧ ∀n:ℕ,∀i:ι,∃V:ℝ→H^{((5+k:ℕ):ℝ)}(X),Continuous V ∧
      ∀t∈Icc (-δ) δ,physical (5+k) (V t)=embed (coordinate i (U (n+k) t)) ∧ ‖V t‖≤B := by
  obtain ⟨B,b0,use⟩:=native_family_tail_paths (ι:=ι) b cap k
  exact ⟨B,b0,use δ U stage⟩

set_option maxHeartbeats 900000 in
/-- The same physical limit has a continuous genuine coordinate realization
at every finite integer Sobolev order; after deleting a fixed finite prefix,
the actual stage lifts converge uniformly in that norm on the original slab. -/
theorem uniform_native_limit_all_orders (b:OrthonormalBasis (Fin 3) ℝ X) (δ:ℝ) (cap:ℕ→ℝ≥0)
    (U:ℕ→ℝ→Piv) (F:ℝ→Piv) (stage:∀n,HasStageGraph b δ cap (n+6) (U n))
    (uc:UniformCauchySeqOn U atTop (Icc (-δ) δ)) (un:TendstoUniformlyOn U F atTop (Icc (-δ) δ))
    (k:ℕ) (i:ι):∃(v:ℕ→ℝ→H^{(k:ℝ)}(X)) (w:ℝ→H^{(k:ℝ)}(X)),
      (∀n,Continuous (v n)) ∧ ContinuousOn w (Icc (-δ) δ) ∧
      (∀n,∀t∈Icc (-δ) δ,physical k (v n t)=embed (coordinate i (U (n+k) t))) ∧
      TendstoUniformlyOn v w atTop (Icc (-δ) δ) ∧
      ∀t∈Icc (-δ) δ,physical k (w t)=embed (coordinate i (F t)) := by
  classical
  let I:=Icc (-δ) δ
  obtain ⟨B,b0,big⟩:=native_tail_paths b δ cap U stage k
  choose Z cZ rZ using (fun n=>big n i)
  obtain ⟨L,pl⟩:=lower_native_physical (5+k) k (by omega)
  obtain ⟨H,ph⟩:=lower_native_physical (5+k) (k+1) (by omega)
  let v:=fun (n:ℕ)(t:ℝ)=>L (Z n t)
  let z:=fun (n:ℕ)(t:ℝ)=>H (Z n t)
  let low:=fun (n:ℕ)(t:ℝ)=>liftRealZero (coordinate i (U (n+k) t))
  have cv(n:ℕ):Continuous (v n):=L.continuous.comp (cZ n)
  have rv(n:ℕ)(t:ℝ)(ti:t∈I):physical k (v n t)=embed (coordinate i (U (n+k) t)):=(pl _).trans (rZ n t ti).1
  have rz(n:ℕ)(t:ℝ)(ti:t∈I):physical (k+1) (z n t)=embed (coordinate i (U (n+k) t)):=(ph _).trans (rZ n t ti).1
  have hb(n:ℕ)(t:ℝ)(ti:t∈I):‖z n t‖≤‖H‖*B:=(H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rZ n t ti).2 (norm_nonneg _))
  have lc:UniformCauchySeqOn (fun n=>U (n+k)) atTop I:=by
    rw [Metric.uniformCauchySeqOn_iff] at uc ⊢
    intro ε ep
    obtain ⟨N,small⟩:=uc ε ep
    exact ⟨N,fun n nh m mh t ti=>small (n+k) (by omega) (m+k) (by omega) t ti⟩
  have lc':UniformCauchySeqOn low atTop I:=((liftRealZero.comp (coordinate i)).uniformContinuous).comp_uniformCauchySeqOn lc
  have ld(n:ℕ)(t:ℝ)(ti:t∈I):(low n t).toDistr=(v n t).toDistr:=by
    rw [←physical_toDistr 0 (low n t),←physical_toDistr k (v n t),rv n t ti]
    exact congrArg (fun q:Lp ℂ 2 volX=>(q:𝓢'(X,ℂ))) (physical_liftRealZero _)
  have zd(n:ℕ)(t:ℝ)(ti:t∈I):(z n t).toDistr=(v n t).toDistr:=by
    rw [←physical_toDistr (k+1) (z n t),←physical_toDistr k (v n t),rz n t ti,rv n t ti]
  let Inv:=fun (q r s:ℝ)=>∀(a:ℕ→ℝ→H^{q}(X))(v:ℕ→ℝ→H^{r}(X))(z:ℕ→ℝ→H^{s}(X))(P:ℝ),0≤P→
    (∀n t,t∈I→‖z n t‖≤P)→(∀n t,t∈I→(a n t).toDistr=(v n t).toDistr)→
    (∀n t,t∈I→(z n t).toDistr=(v n t).toDistr)→UniformCauchySeqOn a atTop I→UniformCauchySeqOn v atTop I
  have zero:Inv 0 (0+(k:ℝ)) (0+(k:ℝ)+1):=Friedrichs.uniformCauchy_intermediate (E:=X) (V:=ℂ) I 0 k
  have interp:Inv ((0:ℕ):ℝ) (k:ℝ) ((k+1:ℕ):ℝ):=by simpa only [Nat.cast_zero,Nat.cast_succ,zero_add] using zero
  have mc:UniformCauchySeqOn v atTop I:=interp low v z (‖H‖*B) (mul_nonneg (norm_nonneg _) b0) hb ld zd lc'
  choose w0 lim using (fun t:I=>cauchySeq_tendsto_of_complete (mc.cauchySeq t.property))
  let w:=fun t:ℝ=>if h:t∈I then w0 ⟨t,h⟩ else 0
  have pt(t:ℝ)(ti:t∈I):Tendsto (fun n=>v n t) atTop (nhds (w t)):=by simpa [w,ti] using lim ⟨t,ti⟩
  have vw:=mc.tendstoUniformlyOn_of_tendsto pt
  refine ⟨v,w,cv,vw.continuousOn (.of_forall fun n=>(cv n).continuousOn),rv,vw,fun t ti=>?_⟩
  have l₁:=((physical k).continuous.tendsto (w t)).comp (pt t ti)
  have sh:Tendsto (fun n:ℕ=>n+k) atTop atTop:=tendsto_atTop.2 fun N=>eventually_atTop.2 ⟨N,fun n hn=>by omega⟩
  have l₂:=((embed.comp (coordinate i)).continuous.tendsto (F t)).comp ((un.tendsto_at ti).comp sh)
  apply tendsto_nhds_unique l₁
  exact l₂.congr (fun n=>(rv n t ti).symm)


set_option maxHeartbeats 750000 in
/-- One envelope bounds the actual limit paths of *all* families with
the given high-frequency ceiling. The constant is fixed before the trajectories
and their limits. -/
theorem uniform_native_limit_cap (b:OrthonormalBasis (Fin 3) ℝ X) (cap:ℕ→ℝ≥0) (k:ℕ) :
    ∃C:ℝ,0≤C ∧ ∀ (δ:ℝ) (U:ℕ→ℝ→Piv) (F:ℝ→Piv),
    (∀n,HasStageGraph b δ cap (n+6) (U n))→UniformCauchySeqOn U atTop (Icc (-δ) δ)→
    TendstoUniformlyOn U F atTop (Icc (-δ) δ)→∀i:ι,∃w:ℝ→H^{(k:ℝ)}(X),
      ContinuousOn w (Icc (-δ) δ) ∧ ∀t∈Icc (-δ) δ,
        physical k (w t)=embed (coordinate i (F t)) ∧ ‖w t‖≤C := by
  obtain ⟨B,b0,tail⟩ := native_family_tail_paths (ι:=ι) b cap k
  obtain ⟨L,down⟩:=lower_native_physical (5+k) k (by omega)
  refine ⟨‖L‖*B,mul_nonneg (norm_nonneg _) b0,fun δ U F st uc un i => ?_⟩
  obtain ⟨v,w,_,cw,rep,conv,pw⟩:=uniform_native_limit_all_orders b δ cap U F st uc un k i
  refine ⟨w,cw,fun t ti=>⟨pw t ti,?_⟩⟩
  apply le_of_tendsto' (conv.tendsto_at ti).norm
  intro n
  obtain ⟨z,_,pz⟩ := tail δ U st n i
  have e : v n t = L (z t) := by
    apply BesselPotentialSpace.ext
    rw [←physical_toDistr k (v n t),←physical_toDistr k (L (z t)),rep n t ti,down,(pz t ti).1]
  rw [e]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (pz t ti).2 (norm_nonneg _))

/-- The actual H⁵ limit is bounded uniformly over *every* datum in the initial
H⁵ ball. Its bound is independent of all higher initial norms. -/
theorem uniform_native_base_limit (b:OrthonormalBasis (Fin 3) ℝ X) (ceiling:ℝ≥0) :
    ∃C:ℝ,0≤C ∧ ∀(cap:ℕ→ℝ≥0),cap 0≤ceiling→∀(δ:ℝ) (U:ℕ→ℝ→Piv) (F:ℝ→Piv),
    (∀n,HasStageGraph b δ cap (n+6) (U n))→UniformCauchySeqOn U atTop (Icc (-δ) δ)→
    TendstoUniformlyOn U F atTop (Icc (-δ) δ)→∀i:ι,∃w:ℝ→H^{(5:ℝ)}(X),
      ContinuousOn w (Icc (-δ) δ) ∧ ∀t∈Icc (-δ) δ,
        physical 5 (w t)=embed (coordinate i (F t)) ∧ ‖w t‖≤C := by
  obtain ⟨C,c0,upper⟩:=native_family_tail_paths_below (ι:=ι) b 0 ceiling
  refine ⟨C,c0,fun cap fit δ U F st uc un i=>?_⟩
  obtain ⟨v,w,_,cw,rep,conv,pw⟩:=uniform_native_limit_all_orders b δ cap U F st uc un 5 i
  refine ⟨w,cw,fun t ti=>⟨pw t ti,?_⟩⟩
  apply le_of_tendsto' (conv.tendsto_at ti).norm
  intro n
  obtain ⟨z,_,e⟩:=upper cap fit δ U st (n+5) i
  have h : v n t=z t := by
    apply BesselPotentialSpace.ext
    rw [←physical_toDistr 5 (v n t),←physical_toDistr 5 (z t),rep n t ti,(e t ti).1]
  exact h ▸ (e t ti).2

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
