module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.RealRegularization
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Nonautonomous nonlinear coefficient substitution on the physical Euclidean pivot -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)
variable {V W:Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- The inhomogeneous substitution on L² is Lipschitz in state and in time. A single initial L²
anchor and a time envelope suffice. -/
theorem physical_nonlinear_substitution (F:ℝ→X→V→W) (K:ℝ≥0)
    (joint:∀t,Continuous (uncurry (F t))) (lip:∀t x,LipschitzWith K (F t x))
    (anchor:MemLp (fun x=>F 0 x 0) 2 μ) (weight:Lp ℝ 2 μ)
    (time:∀t s:ℝ,∀ᵐ x ∂μ,∀v,‖F t x v-F s x v‖≤|t-s| *‖weight x‖) :
    ∃N:ℝ→Lp V 2 μ→Lp W 2 μ,(∀t u,⇑(N t u)=ᵐ[μ] fun x=>F t x (u x)) ∧
      (∀t,LipschitzWith K (N t)) ∧ ∀u,LipschitzWith ‖weight‖₊ (fun t=>N t u) := by
  have meas (t:ℝ) (u:Lp V 2 μ) : AEStronglyMeasurable (fun x=>F t x (u x)) μ :=
    (joint t).comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  have ms0 : AEStronglyMeasurable (fun x=>F 0 x 0) μ:=anchor.aestronglyMeasurable
  have first (u:Lp V 2 μ):MemLp (fun x=>F 0 x (u x)) 2 μ := by
    have diff:MemLp (fun x=>F 0 x (u x)-F 0 x 0) 2 μ :=
      (Lp.memLp u).of_le_mul ((meas 0 u).sub ms0) (ae_of_all _ (fun x=>by simpa using (lip 0 x).norm_sub_le (u x) 0))
    simpa only [Pi.add_def,sub_add_cancel] using diff.add anchor
  have integr (t:ℝ) (u:Lp V 2 μ):MemLp (fun x=>F t x (u x)) 2 μ := by
    have diff:MemLp (fun x=>F t x (u x)-F 0 x (u x)) 2 μ :=
      (Lp.memLp weight).of_le_mul ((meas t u).sub (meas 0 u)) (by
        filter_upwards [time t 0] with x hx
        simpa using hx (u x))
    simpa only [Pi.add_def,sub_add_cancel] using diff.add (first u)
  let N:=fun t (u:Lp V 2 μ)=>(integr t u).toLp (fun x=>F t x (u x))
  have repr (t:ℝ) (u:Lp V 2 μ): ⇑(N t u)=ᵐ[μ] fun x=>F t x (u x):=(integr t u).coeFn_toLp
  refine ⟨N,repr,fun t=>LipschitzWith.of_dist_le_mul (fun u v=>?_),fun u=>LipschitzWith.of_dist_le_mul (fun t s=>?_)⟩
  · rw [dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (N t u) (N t v),Lp.coeFn_sub u v,repr t u,repr t v] with x a b c d
    simp only [a,b,Pi.sub_apply,c,d]
    exact (lip t x).norm_sub_le _ _
  · rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs,mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (N t u) (N s u),repr t u,repr s u,time t s] with x a b c tx
    simp only [a,Pi.sub_apply,b,c]
    exact tx _

variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bounded Lipschitz cutoff fixing the closed ball in an arbitrary normed state space. -/
private theorem bounded_state_cutoff (R:ℝ≥0) :
    ∃Q:H→H,LipschitzWith (R+2) Q ∧ (∀u,‖u‖≤R→Q u=u) ∧ ∀u,‖Q u‖≤(R:ℝ)+1 := by
  let c:=fun u:H=>min (max (0:ℝ) ((R:ℝ)+1-‖u‖)) 1
  let Q:=fun u:H=>c u • u
  have base:LipschitzWith 1 (fun u:H=>(R:ℝ)+1-‖u‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    rw [show ((R:ℝ)+1-‖u‖)-((R:ℝ)+1-‖v‖)=-(‖u‖-‖v‖) by ring,abs_neg]
    exact abs_norm_sub_norm_le u v
  have lipc:LipschitzWith 1 c:=(base.const_max 0).min_const 1
  have c0 (u:H):0≤c u:=le_min (le_max_left _ _) zero_le_one
  have c1 (u:H):c u≤1:=min_le_right _ _
  have outside (u:H) (hu:(R:ℝ)+1<‖u‖):Q u=0 := by
    have x : (R:ℝ)+1-‖u‖≤0:=by linarith
    simp [Q,c,max_eq_left x]
  have near (u:H) (hu:‖u‖≤R):Q u=u := by
    have x : (1:ℝ)≤max 0 ((R:ℝ)+1-‖u‖):=le_max_of_le_right (by linarith)
    simp only [Q,c,min_eq_right x,one_smul]
  have size (u:H):‖Q u‖≤(R:ℝ)+1 := by
    by_cases hu:‖u‖≤(R:ℝ)+1
    · change ‖c u • u‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (c0 u)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (c1 u)).trans hu
    · rw [outside u (lt_of_not_ge hu),norm_zero]
      positivity
  have slope (u v:H) (hu:‖u‖≤(R:ℝ)+1): ‖Q u-Q v‖≤((R:ℝ)+2)*‖u-v‖ := by
    have changeQ:Q u-Q v=(c u-c v) • u+c v • (u-v):=by simp only [Q,sub_smul,smul_sub];abel
    have dc : |c u-c v|≤‖u-v‖:=by simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using lipc.norm_sub_le u v
    calc
      _ ≤ ‖(c u-c v) • u‖+‖c v • (u-v)‖:=changeQ ▸ norm_add_le _ _
      _ = |c u-c v| * ‖u‖+c v*‖u-v‖:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (c0 v)]
      _ ≤ ‖u-v‖*((R:ℝ)+1)+1*‖u-v‖:=add_le_add (mul_le_mul dc hu (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (c1 v) (norm_nonneg _))
      _ = _:=by ring
  refine ⟨Q,LipschitzWith.of_dist_le_mul (fun u v=>?_),near,size⟩
  simp only [dist_eq_norm,NNReal.coe_add,NNReal.coe_ofNat]
  by_cases hu:‖u‖≤(R:ℝ)+1
  · exact slope u v hu
  by_cases hv:‖v‖≤(R:ℝ)+1
  · rw [norm_sub_rev (Q u) (Q v),norm_sub_rev u v]
    exact slope v u hv
  · rw [outside u (lt_of_not_ge hu),outside v (lt_of_not_ge hv),sub_self,norm_zero]
    positivity

variable {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℝ V] [CompleteSpace V] [NormedSpace ℝ W]

/-- A state cutoff gives the sandwiched Banach ODE on a prescribed closed slab. Its physical
source is uncut inside the requested ball. -/
theorem regularized_physical_slab_with_source
    (J:Lp V 2 μ→L[ℝ]Lp Z 2 μ) (S:Lp W 2 μ→L[ℝ]Lp V 2 μ)
    (F:ℝ→X→Z→W) (K:ℝ≥0) (joint:∀t,Continuous (uncurry (F t)))
    (lip:∀t x,LipschitzWith K (F t x)) (anchor:MemLp (fun x=>F 0 x 0) 2 μ)
    (weight:Lp ℝ 2 μ) (time:∀t s:ℝ,∀ᵐ x ∂μ,∀z,‖F t x z-F s x z‖≤|t-s| *‖weight x‖)
    (R T:ℝ≥0) (u₀:Lp V 2 μ) :
    ∃ (U:ℝ→Lp V 2 μ) (G:ℝ→Lp W 2 μ),U 0=u₀ ∧ ContinuousOn U (Icc (-(T:ℝ)) T) ∧
      ContinuousOn G (Icc (-(T:ℝ)) T) ∧
      (∀t∈Icc (-(T:ℝ)) T,HasDerivWithinAt U (S (G t)) (Icc (-(T:ℝ)) T) t) ∧
      ∀t∈Icc (-(T:ℝ)) T,‖U t‖≤R→⇑(G t)=ᵐ[μ] (fun x=>F t x (J (U t) x)) := by
  obtain ⟨N,repr,state,clock⟩:=physical_nonlinear_substitution F K joint lip anchor weight time
  obtain ⟨Q,lq,fixed,size⟩:=bounded_state_cutoff (H:=Lp V 2 μ) R
  let f:=fun t (u:Lp V 2 μ)=>S (N t (J (Q u)))
  let Ks:ℝ≥0:=‖S‖₊*(K*(‖J‖₊*(R+2)))
  have ls (t:ℝ):LipschitzWith Ks (f t) :=
    S.lipschitzWith.comp ((state t).comp (J.lipschitzWith.comp lq))
  have ct (u:Lp V 2 μ):Continuous (fun t=>f t u):=
    S.continuous.comp (clock (J (Q u))).continuous
  let L:ℝ≥0:=‖S‖₊*(K*(‖J‖₊*(R+1))+(‖weight‖₊*T+‖N 0 0‖₊))
  have rate (t:ℝ) (ht:t∈Icc (-(T:ℝ)) T) (u:Lp V 2 μ):‖f t u‖≤L := by
    have ts : |t|≤T:=abs_le.2 ht
    have ts' : ‖t-(0:ℝ)‖≤T:=by simpa [Real.norm_eq_abs] using ts
    have time0 : ‖N t 0‖≤‖weight‖*(T:ℝ)+‖N 0 0‖ := by
      have h:‖N t 0-N 0 0‖≤‖weight‖*T :=
        ((clock 0).norm_sub_le t 0).trans (mul_le_mul_of_nonneg_left ts' (norm_nonneg _))
      exact (norm_le_norm_sub_add (N t 0) (N 0 0)).trans (add_le_add_left h _)
    have jets : ‖J (Q u)‖≤‖J‖*((R:ℝ)+1):=
      (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (size u) (norm_nonneg _))
    have h:‖N t (J (Q u))-N t 0‖≤(K:ℝ)*(‖J‖*((R:ℝ)+1)):=by
      have a:‖N t (J (Q u))-N t 0‖≤(K:ℝ)*‖J (Q u)‖:=by simpa only [sub_zero] using (state t).norm_sub_le (J (Q u)) 0
      exact a.trans (mul_le_mul_of_nonneg_left jets K.coe_nonneg)
    have moving:=(norm_le_norm_sub_add (N t (J (Q u))) (N t 0)).trans (add_le_add h time0)
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left moving (norm_nonneg _))
  let t₀:Icc (-(T:ℝ)) T:=⟨0,neg_nonpos.2 T.coe_nonneg,T.coe_nonneg⟩
  have pr:IsPicardLindelof f t₀ u₀ (L*T) 0 L Ks := {
    lipschitzOnWith := fun t _=>(ls t).lipschitzOnWith
    continuousOn := fun u _=>(ct u).continuousOn
    norm_le := fun t ht u _=>rate t ht u
    mul_max_le := by
      change (L:ℝ)*max ((T:ℝ)-0) (0-(-(T:ℝ)))≤((L*T:ℝ≥0):ℝ)-(0:ℝ≥0)
      simp }
  obtain ⟨U,initial,du⟩:=pr.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have uc:ContinuousOn U (Icc (-(T:ℝ)) T):=fun t ht=>(du t ht).continuousWithinAt
  have nc:Continuous (uncurry N):=continuous_prod_of_continuous_lipschitzWith' _ K state (fun u=>(clock u).continuous)
  let G:=fun t=>N t (J (Q (U t)))
  have gc:ContinuousOn G (Icc (-(T:ℝ)) T):=nc.comp_continuousOn
    (continuousOn_id.prodMk (J.continuous.comp_continuousOn (lq.continuous.comp_continuousOn uc)))
  refine ⟨U,G,initial,uc,gc,du,fun t _ hR=>?_⟩
  simpa only [G,fixed _ hR] using repr t (J (Q (U t)))

/-- It suffices for the physical nonlinearity to be Lipschitz on the pointwise smoothed-jet range
of the state ball. -/
theorem regularized_jet_with_source
    (J:Lp V 2 μ→L[ℝ]Lp Z 2 μ) (S:Lp W 2 μ→L[ℝ]Lp V 2 μ)
    (D:ℝ≥0) (supJ:∀u,∀ᵐ x ∂μ,‖J u x‖≤(D:ℝ)*‖u‖) (R T:ℝ≥0)
    (F:ℝ→X→Z→W) (K:ℝ≥0) (joint:∀t,Continuous (uncurry (F t)))
    (lip:∀t x,LipschitzOnWith K (F t x) (Metric.closedBall 0 ((D:ℝ)*R+1)))
    (anchor:MemLp (fun x=>F 0 x 0) 2 μ) (weight:Lp ℝ 2 μ)
    (time:∀t s:ℝ,∀ᵐ x ∂μ,∀z∈Metric.closedBall 0 ((D:ℝ)*R+1),
      ‖F t x z-F s x z‖≤|t-s| *‖weight x‖)
    (u₀:Lp V 2 μ) :
    ∃ (U:ℝ→Lp V 2 μ) (G:ℝ→Lp W 2 μ),U 0=u₀ ∧ ContinuousOn U (Icc (-(T:ℝ)) T) ∧
      ContinuousOn G (Icc (-(T:ℝ)) T) ∧
      (∀t∈Icc (-(T:ℝ)) T,HasDerivWithinAt U (S (G t)) (Icc (-(T:ℝ)) T) t) ∧
      ∀t∈Icc (-(T:ℝ)) T,‖U t‖≤R→⇑(G t)=ᵐ[μ] (fun x=>F t x (J (U t) x)) := by
  obtain ⟨Q,lq,fixed,size⟩:=bounded_state_cutoff (H:=Z) (D*R)
  let G:=fun t x (z:Z)=>F t x (Q z)
  have q0: Q 0=0:=fixed _ (by rw [norm_zero]; exact (D*R).coe_nonneg)
  have range (z:Z):Q z∈Metric.closedBall 0 ((D:ℝ)*R+1):=by simpa only [Metric.mem_closedBall,dist_zero_right,NNReal.coe_mul] using size z
  have cg (t:ℝ):Continuous (uncurry (G t)) := (joint t).comp (continuous_fst.prodMk (lq.continuous.comp continuous_snd))
  have gl (t:ℝ) (x:X):LipschitzWith (K*(D*R+2)) (G t x) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    calc
      _ ≤ (K:ℝ)*dist (Q u) (Q v):=(lip t x).dist_le_mul _ (range u) _ (range v)
      _ ≤ (K:ℝ)*(((D*R+2:ℝ≥0):ℝ)*dist u v):=mul_le_mul_of_nonneg_left (lq.dist_le_mul _ _) K.coe_nonneg
      _ = _:=by rw [NNReal.coe_mul,mul_assoc]
  have ga:MemLp (fun x=>G 0 x 0) 2 μ:=by simpa only [G,q0] using anchor
  have gt (t s:ℝ):∀ᵐ x ∂μ,∀z,‖G t x z-G s x z‖≤|t-s| *‖weight x‖ := by
    filter_upwards [time t s] with x hx using fun z=>hx (Q z) (range z)
  obtain ⟨U,Wt,iv,cont,sc,du,ode⟩:=regularized_physical_slab_with_source J S G _ cg gl ga weight gt R T u₀
  refine ⟨U,Wt,iv,cont,sc,du,fun t ht hR=>?_⟩
  filter_upwards [ode t ht hR,supJ (U t)] with x hx hu
  exact hx.trans (congrArg (F t x) (fixed _ (hu.trans (mul_le_mul_of_nonneg_left hR D.coe_nonneg))))

open scoped ContDiff Topology

/-- A smooth compact perturbation of a linear principal rate has local jet Lipschitz bounds and an
L² time envelope. -/
theorem localized_jet_bounds [FiniteDimensional ℝ Z] (F:((ℝ×X)×Z)→W) (sf:ContDiff ℝ 1 F)
    (L:Z→L[ℝ]W) (Q:Set (ℝ×X)) (cq:IsCompact Q)
    (off:∀p∉Q,∀z,F (p,z)=L z) :
    MemLp (fun x:X=>F ((0,x),0)) 2 μ ∧
      ∀r:ℝ,∃ (K:ℝ≥0) (w:Lp ℝ 2 μ),
        (∀t x,LipschitzOnWith K (fun z=>F ((t,x),z)) (Metric.closedBall 0 r)) ∧
        ∀t s:ℝ,∀ᵐ x ∂μ,∀z∈Metric.closedBall 0 r,
          ‖F ((t,x),z)-F ((s,x),z)‖≤|t-s| * ‖w x‖ := by
  classical
  let D:Set X:=Prod.snd '' Q
  have cd:IsCompact D:=cq.image continuous_snd
  have hD {t:ℝ} {x:X} (h:(t,x)∈Q):x∈D:=⟨(t,x),h,rfl⟩
  have h0:HasCompactSupport (fun x:X=>F ((0,x),0)) := by
    apply cd.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ cd.isClosed
    intro x hx
    by_contra hn
    have nx:(0,x)∉Q:=fun a=>hn (hD a)
    exact hx (by change F ((0,x),0)=0;rw [off _ nx,map_zero])
  have c0:Continuous (fun x:X=>F ((0,x),0)):=sf.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  refine ⟨c0.memLp_of_hasCompactSupport h0,fun r=>?_⟩
  let P:((ℝ×X)×Z)→L[ℝ]W:=L.comp (ContinuousLinearMap.snd ℝ (ℝ×X) Z)
  obtain ⟨m,hm⟩:= (cq.prod (isCompact_closedBall (0:Z) r)).bddAbove_image
    (sf.continuous_fderiv (by norm_num)).norm.continuousOn
  let K:ℝ≥0:=⟨max 0 (max m ‖P‖),le_max_left _ _⟩
  let C:Set ((ℝ×X)×Z):=univ ×ˢ Metric.closedBall 0 r
  have bc (p:(ℝ×X)×Z) (hp:p∈C):‖fderiv ℝ F p‖₊≤K := by
    change ‖fderiv ℝ F p‖ ≤ max 0 (max m ‖P‖)
    apply le_max_of_le_right
    by_cases h:p.1∈Q
    · exact le_max_of_le_left (hm ⟨p,⟨h,hp.2⟩,rfl⟩)
    · have outside:∀ᶠ q in 𝓝 p,q.1∉Q:=
        continuousAt_fst.eventually (cq.isClosed.isOpen_compl.mem_nhds h)
      have near:F=ᶠ[𝓝 p] ⇑P:=by
        filter_upwards [outside] with q hq using off q.1 hq q.2
      rw [near.fderiv_eq,P.fderiv]
      exact le_max_right _ _
  have lips:LipschitzOnWith K F C:=Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun p _=>(sf.differentiable (by norm_num) p)) bc (convex_univ.prod (convex_closedBall 0 r))
  let w:Lp ℝ 2 μ:=indicatorConstLp 2 cd.measurableSet (cd.measure_lt_top.ne) (K:ℝ)
  refine ⟨K,w,fun t x=>LipschitzOnWith.of_dist_le_mul (fun v hv z hz=>?_),fun t s=>?_⟩
  · have a:=lips.dist_le_mul _ ((show ((t,x),v)∈C from ⟨mem_univ _,hv⟩))
        _ ((show ((t,x),z)∈C from ⟨mem_univ _,hz⟩))
    simpa [Prod.dist_eq] using a
  · have ww:⇑w=ᵐ[μ] D.indicator (fun _=>(K:ℝ)):=indicatorConstLp_coeFn
    filter_upwards [ww] with x hx
    intro z hz
    by_cases hd:x∈D
    · rw [hx,indicator_of_mem hd,Real.norm_eq_abs,abs_of_nonneg K.coe_nonneg,mul_comm]
      have a:=lips.dist_le_mul _ (show ((t,x),z)∈C from ⟨mem_univ _,hz⟩)
        _ (show ((s,x),z)∈C from ⟨mem_univ _,hz⟩)
      simpa [Prod.dist_eq,dist_eq_norm,Real.norm_eq_abs] using a
    · rw [off (t,x) (fun ht=>hd (hD ht)),off (s,x) (fun hs=>hd (hD hs)),sub_self,norm_zero]
      positivity

section CurveLifting
variable {A B C:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- Integrate a lifted velocity in the stronger space; no bounded inverse of the physical
realization is required. -/
theorem lift_regularized_curve (J:A→L[ℝ]B) (P:B→L[ℝ]C) (U:ℝ→C) (G:ℝ→A)
    (T:ℝ) (ht:0<T) (gc:ContinuousOn G (Icc (-T) T)) (z:B) (init:P z=U 0)
    (rate:∀t∈Icc (-T) T,HasDerivWithinAt U (P (J (G t))) (Icc (-T) T) t) :
    ∃V:ℝ→B,ContDiff ℝ 1 V ∧ V 0=z ∧ ∀t∈Icc (-T) T,
      P (V t)=U t ∧ HasDerivAt V (J (G t)) t := by
  have ab:-T<T:=by linarith
  let g:=IccExtend ab.le (fun x:Icc (-T) T=>J (G x))
  have cg:Continuous g:=(continuous_IccExtend_iff (h:=ab.le)).2
    (continuousOn_iff_continuous_domRestrict.mp (J.continuous.comp_continuousOn gc))
  have eg (r:ℝ) (hr:r∈Icc (-T) T):g r=J (G r):=IccExtend_of_mem _ _ hr
  let V:=fun r:ℝ=>z+∫s in (0:ℝ)..r,g s
  have dv (r:ℝ):HasDerivAt V (g r) r:=(intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable 0 r) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_add _
  have v0:V 0=z:=by simp [V]
  have dr:deriv V=g:=funext fun r=>(dv r).deriv
  have inside (r:ℝ) (hr:r∈Icc (-T) T):HasDerivAt V (J (G r)) r:=(eg r hr) ▸ dv r
  have pc (r:ℝ) (hr:r∈Icc (-T) T):HasDerivWithinAt (P ∘ V) (P (J (G r))) (Icc (-T) T) r:=
    (P.hasFDerivAt.comp_hasDerivAt r (inside r hr)).hasDerivWithinAt
  have eq:EqOn (P ∘ V) U (Icc (-T) T):=by
    apply (convex_Icc (-T) T).eqOn_of_fderivWithin_eq (𝕜:=ℝ) (x:=0)
      (fun r hr=>(pc r hr).differentiableWithinAt) (fun r hr=>(rate r hr).differentiableWithinAt)
      (uniqueDiffOn_Icc ab) _ ⟨by linarith,ht.le⟩ (by simpa only [Function.comp_apply,v0] using init)
    intro r hr
    exact ((pc r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ab r hr)).trans
      ((rate r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ab r hr)).symm
  exact ⟨V,contDiff_one_iff_deriv.mpr ⟨fun r=>(dv r).differentiableAt,dr ▸ cg⟩,
    v0,fun r hr=>⟨eq hr,inside r hr⟩⟩
end CurveLifting

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
