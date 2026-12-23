module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.RealRegularization
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.CoefficientEstimates
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The physical weak jet graph of native integer Sobolev spaces -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Function MeasureTheory
open scoped ENNReal SchwartzMap LineDeriv BesselPotentialSpace BoundedContinuousFunction
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)
local notation "CC" => Lp ℂ 2 μ

private theorem native_ordered_lift {j k:ℕ} (le:j≤k) (dirs:Fin j→X) :
    ∃N:Native k→L[ℂ]Native (k-j),∀u,(N u).toDistr=∂^{dirs} u.toDistr := by
  let P:=fun s:ℝ=>∃N:Native k→L[ℂ]H^{s}(X),∀u,(N u).toDistr=∂^{dirs} u.toDistr
  exact (congrArg P (Nat.cast_sub (R:=ℝ) le).symm).mp (Sobolev.bounded_native_jet (k:ℝ) dirs)

private theorem test_ordered_distr {j:ℕ} (dirs:Fin j→X) (f:𝓢(X,ℂ)) :
    ∂^{dirs} (f:𝓢'(X,ℂ))=((∂^{dirs} f:𝓢(X,ℂ)):𝓢'(X,ℂ)) := by
  induction j with
  | zero => simp only [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ j ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left dirs (f:𝓢'(X,ℂ)),
      LineDeriv.iteratedLineDerivOp_succ_left dirs f,ih (Fin.tail dirs)]
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq _ _

/-- Native Hᵏ is the physical L² graph of the ordered frame derivatives. Two spare orders give a
bounded continuous representative in ℝ³. -/
theorem native_ordered_physical_graph (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ) :
    ∃D:FrameIndex 3 k→Native k→L[ℂ]CC,
      (∀α u,(D α u:𝓢'(X,ℂ))=∂^{fun i=>b (α.2 i)} u.toDistr) ∧
      (∃C A:ℝ,0≤C ∧ 0≤A ∧ ∀u,‖u‖≤C*∑α,‖D α u‖ ∧ (∑α,‖D α u‖)≤A*‖u‖) ∧
      ∀α,α.1.val+2≤k→∃B:Native k→L[ℂ](X→ᵇℂ),∀u,⇑(D α u)=ᵐ[μ] B u := by
  classical
  obtain ⟨J,dense,test,C,c0,native⟩:=Sobolev.native_schwartz_frame_control b k
  choose N nq using (fun α:FrameIndex 3 k=>native_ordered_lift (Nat.le_of_lt_succ α.1.isLt) (fun i=>b (α.2 i)))
  let D:=fun α:FrameIndex 3 k=>(physical (k-α.1.val)).comp (N α)
  have dist (α:FrameIndex 3 k) (u:Native k) :
      (D α u:𝓢'(X,ℂ))=∂^{fun i=>b (α.2 i)} u.toDistr :=
    (physical_toDistr _ _).trans (nq α u)
  have testD (α:FrameIndex 3 k) (f:𝓢(X,ℂ)):D α (J f)=(Sobolev.frameTestDerivative b α.2 f).toLp 2 μ := by
    apply RealRegularization.phys_injective
    change (D α (J f):𝓢'(X,ℂ))=((Sobolev.frameTestDerivative b α.2 f).toLp 2 μ:𝓢'(X,ℂ))
    rw [dist,test,Lp.toTemperedDistribution_toLp_eq]
    exact test_ordered_distr _ _
  let A:=∑α,‖D α‖
  have sup (u:Native k):(∑α,‖D α u‖)≤A*‖u‖ := by
    dsimp only [A]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun α _=>(D α).le_opNorm u
  have cn:Continuous (fun u:Native k=>∑α,‖D α u‖):=
    continuous_finsetSum _ fun α _=>(D α).continuous.norm
  have low (u:Native k):‖u‖≤C*∑α,‖D α u‖ := by
    refine dense.induction_on (p:=fun y=>‖y‖≤C*∑α,‖D α y‖) u
      (isClosed_le continuous_norm (continuous_const.mul cn)) (fun f=>?_)
    apply native f _ (Finset.sum_nonneg fun _ _=>norm_nonneg _)
    intro j hj a
    let α:FrameIndex 3 k:=⟨⟨j,Nat.lt_succ_of_le hj⟩,a⟩
    calc
      _ = ‖D α (J f)‖:=congrArg norm (testD α f).symm
      _ ≤ _:=Finset.single_le_sum (f:=fun β=>‖D β (J f)‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ α)
  refine ⟨D,dist,⟨C,A,c0,Finset.sum_nonneg fun _ _=>norm_nonneg _,fun u=>⟨low u,sup u⟩⟩,?_⟩
  intro α hα
  obtain ⟨B,bound⟩:=physical_bounded_representative (k-α.1.val) (by omega)
  exact ⟨B.comp (N α),fun u=>bound (N α u)⟩

open Set
open scoped ContDiff Topology

/-- Canonical bounded continuous physical realization in dimension three,
with two spare integer derivatives. -/
def nativeContinuous (r:ℕ) : Native (r+2)→L[ℂ](X→ᵇℂ):=
  (physical_bounded_representative (r+2) (by omega)).choose

theorem nativeContinuous_ae (r:ℕ) (u:Native (r+2)):
    ⇑(physical (r+2) u)=ᵐ[μ] nativeContinuous r u :=
  (physical_bounded_representative (r+2) (by omega)).choose_spec u

private theorem nativeContinuous_test (r:ℕ) (u:Native (r+2))
    (f:𝓢(X,ℂ)) (hu:u.toDistr=(f:𝓢'(X,ℂ))) :
    (nativeContinuous r u:X→ℂ)=f := by
  have phys:physical (r+2) u=f.toLp 2 μ:=RealRegularization.phys_injective ((physical_toDistr _ _).trans
    (hu.trans (Lp.toTemperedDistribution_toLp_eq f).symm))
  apply ((nativeContinuous r u).continuous.ae_eq_iff_eq μ f.continuous).mp
  exact (nativeContinuous_ae r u).symm.trans (phys ▸ f.coeFn_toLp 2 μ)

private def assembleFDeriv (b:OrthonormalBasis (Fin 3) ℝ X): (Fin 3→ℂ)→L[ℝ](X→L[ℝ]ℂ):=
  (show (Fin 3→ℂ)→ₗ[ℝ](X→L[ℝ]ℂ) from {
    toFun:=b.toBasis.constrL
    map_add':=by
      intro v w
      apply ContinuousLinearMap.ext
      intro x
      simp [Module.Basis.constrL_apply,smul_add,Finset.sum_add_distrib]
    map_smul':=by
      intro c v
      apply ContinuousLinearMap.ext
      intro x
      simp [Module.Basis.constrL_apply,Finset.smul_sum,mul_comm,mul_left_comm,mul_assoc] }).toContinuousLinearMap

private theorem assembleFDeriv_coords (b:OrthonormalBasis (Fin 3) ℝ X) (T:X→L[ℝ]ℂ):
    assembleFDeriv b (fun i=>T (b i))=T := by
  have eq: (assembleFDeriv b (fun i=>T (b i))).toLinearMap=T.toLinearMap:=by
    apply b.toBasis.ext
    intro i
    exact Module.Basis.constrL_basis _ _ _
  exact ContinuousLinearMap.ext (fun x=>LinearMap.congr_fun eq x)

private theorem uniformTuple {α:Type*} {f:ℕ→α→Fin 3→ℂ} {g:α→Fin 3→ℂ}
    (h:∀i,TendstoUniformly (fun n x=>f n x i) (fun x=>g x i) atTop) :
    TendstoUniformly f g atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  have ev:∀i:Fin 3,∀ᶠn in atTop,∀x,dist (g x i) (f n x i)<ε:=fun i=>Metric.tendstoUniformly_iff.1 (h i) ε hε
  filter_upwards [eventually_all.2 ev] with n hn
  exact fun x=>(dist_pi_lt_iff hε).2 (fun i=>hn i x)

/-- Uniform convergence of the native derivative representatives gives the classical derivative. -/
private theorem nativeContinuous_derivative (b:OrthonormalBasis (Fin 3) ℝ X) (r:ℕ) :
    ∃D:Fin 3→Native (r+1+2)→L[ℂ]Native (r+2),
      (∀i u,(D i u).toDistr=∂_{b i} u.toDistr) ∧
      ∀u x,HasFDerivAt (nativeContinuous (r+1) u:X→ℂ)
        (assembleFDeriv b (fun i=>nativeContinuous r (D i u) x)) x := by
  choose D dd rest using (fun i:Fin 3=>Sobolev.integerAction_first_derivative (r+2) (b i))
  refine ⟨D,dd,fun u=>?_⟩
  obtain ⟨J,dense,test⟩:=Sobolev.schwartz_dense_native (E:=X) ((r+1+2:ℕ):ℝ)
  obtain ⟨v,hv,conv⟩:=mem_closure_iff_seq_limit.mp (dense u)
  choose f eq using hv
  have conv':Tendsto (fun n=>J (f n)) atTop (𝓝 u) := by simpa only [eq] using conv
  let C:=fun i:Fin 3=>(nativeContinuous r).comp (D i)
  let G:=fun x:X=>assembleFDeriv b (fun i=>C i u x)
  have exact0 (n:ℕ):(nativeContinuous (r+1) (J (f n)):X→ℂ)=f n:=nativeContinuous_test _ _ _ (test _)
  have exactD (i:Fin 3) (n:ℕ):(C i (J (f n)):X→ℂ) = (∂_{b i} (f n):𝓢(X,ℂ)):=by
    apply nativeContinuous_test
    exact (dd i (J (f n))).trans ((congrArg (fun T:𝓢'(X,ℂ)=>∂_{b i} T) (test (f n))).trans
      (TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (f n) (b i)))
  have uni (i:Fin 3):TendstoUniformly (fun n x=>C i (J (f n)) x) (fun x=>C i u x) atTop:=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ((C i).continuous.continuousAt.tendsto.comp conv')
  have ut:TendstoUniformly (fun n x i=>C i (J (f n)) x) (fun x i=>C i u x) atTop:=uniformTuple uni
  have un:TendstoUniformly (fun n x=>assembleFDeriv b (fun i=>C i (J (f n)) x)) G atTop:=
    (assembleFDeriv b).uniformContinuous.comp_tendstoUniformly ut
  have der (n:ℕ) (x:X):HasFDerivAt (f n:X→ℂ) (assembleFDeriv b (fun i=>C i (J (f n)) x)) x:=by
    have ex:(fun i=>C i (J (f n)) x)=(fun i=>fderiv ℝ (f n:X→ℂ) x (b i)):=by
      funext i
      rw [congrFun (exactD i n) x]
      rfl
    rw [ex,assembleFDeriv_coords]
    exact (((f n).smooth 1).differentiable_one x).hasFDerivAt
  have un0:TendstoUniformly (fun n=>((nativeContinuous (r+1) (J (f n))):X→ℂ)) (nativeContinuous (r+1) u) atTop:=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ((nativeContinuous (r+1)).continuous.continuousAt.tendsto.comp conv')
  exact fun x=>hasFDerivAt_of_tendstoUniformly un der (fun y=>by simpa only [←exact0] using un0.tendsto_at y) x

/-- A physical Hʳ⁺² representative on ℝ³ is Cʳ. -/
theorem nativeContinuous_contDiff (b:OrthonormalBasis (Fin 3) ℝ X) (r:ℕ)
    (u:Native (r+2)):ContDiff ℝ r (nativeContinuous r u:X→ℂ) := by
  induction r with
  | zero => exact contDiff_zero.2 (nativeContinuous 0 u).continuous
  | succ r ih =>
    obtain ⟨D,_,der⟩:=nativeContinuous_derivative b r
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_,(assembleFDeriv b).contDiff.comp
      (contDiff_pi.2 (fun i=>ih (D i u))),der u⟩

private theorem last_frame_jet {j:ℕ} (b:OrthonormalBasis (Fin 3) ℝ X) (f:X→ℂ)
    (sf:ContDiff ℝ (j+1:ℕ) f) (x:X) (v:Fin (j+1)→Fin 3):
    frameJet b f x v=frameJet b (fun y=>fderiv ℝ f y (b (v (Fin.last j)))) x (Fin.init v) := by
  let ev: (X→L[ℝ]ℂ)→L[ℝ]ℂ:=ContinuousLinearMap.apply ℝ ℂ (b (v (Fin.last j)))
  have sg:ContDiff ℝ j (fderiv ℝ f):=(contDiff_succ_iff_fderiv.mp sf).2.2
  unfold frameJet
  rw [iteratedFDeriv_succ_apply_right]
  change _ = iteratedFDeriv ℝ j (ev ∘ fderiv ℝ f) x (fun i=>b ((Fin.init v) i))
  rw [ev.iteratedFDeriv_comp_left sg.contDiffAt le_rfl]
  rfl

/-- The ordered weak derivatives of the Sobolev representative agree with its classical frame
jets, including their L² representatives. -/
theorem nativeContinuous_frameJet (b:OrthonormalBasis (Fin 3) ℝ X) (r j:ℕ) (a:Fin j→Fin 3) :
    ∃N:Native (r+j+2)→L[ℂ]Native (r+2),∀u,
      (N u).toDistr=∂^{fun i=>b (a i)} u.toDistr ∧
      (∀x,nativeContinuous r (N u) x=frameJet b (nativeContinuous (r+j) u:X→ℂ) x a) ∧
      ⇑(physical (r+2) (N u))=ᵐ[μ] fun x=>frameJet b (nativeContinuous (r+j) u:X→ℂ) x a := by
  have h:∃N:Native (r+j+2)→L[ℂ]Native (r+2),∀u,
      (N u).toDistr=∂^{fun i=>b (a i)} u.toDistr ∧
      ∀x,nativeContinuous r (N u) x=frameJet b (nativeContinuous (r+j) u:X→ℂ) x a := by
    induction j with
    | zero =>
      refine ⟨ContinuousLinearMap.id ℂ _,fun u=>⟨rfl,fun x=>?_⟩⟩
      exact (iteratedFDeriv_zero_apply (𝕜:=ℝ) (f:=(nativeContinuous r u:X→ℂ)) (x:=x) _).symm
    | succ j ih =>
      obtain ⟨N,hn⟩:=ih (Fin.init a)
      obtain ⟨D,d,der⟩:=nativeContinuous_derivative b (r+j)
      let i:=a (Fin.last j)
      refine ⟨N.comp (D i),fun u=>⟨?_,fun x=>?_⟩⟩
      · rw [LineDeriv.iteratedLineDerivOp_succ_right]
        exact ((hn (D i u)).1).trans (congrArg (fun T:𝓢'(X,ℂ)=>∂^{fun h=>b ((Fin.init a) h)} T) (d i u))
      · let f:X→ℂ:=nativeContinuous (r+j+1) u
        have sf:ContDiff ℝ (j+1:ℕ) f:=(nativeContinuous_contDiff b (r+j+1) u).of_le
          (by exact_mod_cast (show j+1≤r+j+1 by omega))
        have ev:(fun y=>fderiv ℝ f y (b i))=nativeContinuous (r+j) (D i u):=by
          funext y
          rw [(der u y).fderiv]
          exact Module.Basis.constrL_basis _ _ _
        change nativeContinuous r (N (D i u)) x=frameJet b f x a
        rw [last_frame_jet b f sf]
        change _=frameJet b (fun y=>fderiv ℝ f y (b i)) x (Fin.init a)
        rw [ev]
        exact (hn _).2 _
  obtain ⟨N,n⟩:=h
  refine ⟨N,fun u=>⟨(n u).1,(n u).2,?_⟩⟩
  exact (nativeContinuous_ae r _).trans (ae_of_all _ ((n u).2))

/-- A classical directional derivative that belongs to L² is also the distributional derivative of
the L² field. -/
theorem physical_distribution_derivative (u:X→ℂ) (du:Differentiable ℝ u) (e:X)
    (f g:CC) (fe:⇑f=ᵐ[μ] u) (ge:⇑g=ᵐ[μ] fun x=>fderiv ℝ u x e) :
    ∂_{e} (f:𝓢'(X,ℂ))=(g:𝓢'(X,ℂ)) := by
  have hu:MemLp u 2 μ:=(memLp_congr_ae fe).1 (Lp.memLp f)
  have hv:MemLp (fun x=>fderiv ℝ u x e) 2 μ:=(memLp_congr_ae ge).1 (Lp.memLp g)
  ext1 ψ
  have dj:MemLp (fun x=>fderiv ℝ (ψ:X→ℂ) x e) 2 μ:=by
    have op:(⇑(∂_{e} ψ:𝓢(X,ℂ)))=(fun x=>fderiv ℝ (ψ:X→ℂ) x e):=
      funext (SchwartzMap.lineDerivOp_apply_eq_fderiv e ψ)
    rw [←op]
    exact (∂_{e} ψ:𝓢(X,ℂ)).memLp 2 μ
  have djf:Integrable (fun x=>fderiv ℝ (ψ:X→ℂ) x e * u x) μ:=dj.integrable_mul hu
  have fh:Integrable (fun x=>ψ x*fderiv ℝ u x e) μ:=(ψ.memLp 2 μ).integrable_mul hv
  have fh₀:Integrable (fun x=>ψ x*u x) μ:=(ψ.memLp 2 μ).integrable_mul hu
  have ipp:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable djf fh fh₀
    (fun x _=>(ψ.smooth 1).differentiable_one x) (fun x _=>du x)
  simp only [TemperedDistribution.lineDerivOp_apply_apply,Lp.toTemperedDistribution_apply,
    _root_.neg_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,smul_eq_mul,neg_mul,integral_neg]
  calc
    _ = -(∫x,fderiv ℝ (ψ:X→ℂ) x e * u x ∂μ):=by
      congr 1
      apply integral_congr_ae
      filter_upwards [fe] with x h using congrArg (fun z=>fderiv ℝ (ψ:X→ℂ) x e*z) h
    _ = ∫ x,ψ x*fderiv ℝ u x e ∂μ:=ipp.symm
    _ = _:=by
      apply integral_congr_ae
      filter_upwards [ge] with x h using congrArg (fun z=>ψ x*z) h.symm

/-- The continuous integer-order Sobolev embedding preserves the physical L² realization. -/
theorem lower_native_physical (n k:ℕ) (h:k≤n):
    ∃L:Native n→L[ℂ]Native k,∀u,physical k (L u)=physical n u := by
  obtain ⟨L,e⟩:=Sobolev.lower_native (E:=X) (show (k:ℝ)≤n by exact_mod_cast h)
  refine ⟨L,fun u=>RealRegularization.phys_injective ?_⟩
  change (physical k (L u):𝓢'(X,ℂ))=(physical n u:𝓢'(X,ℂ))
  rw [physical_toDistr,physical_toDistr,e]

private theorem highClassicalJet {N j:ℕ} (hj:j≤N) (b:OrthonormalBasis (Fin 3) ℝ X) (a:Fin j→Fin 3)
    (u:Native (N+2)) :
    ∃q:CC,(q:𝓢'(X,ℂ))=∂^{fun i=>b (a i)} u.toDistr ∧
      ⇑q=ᵐ[μ] fun x=>frameJet b (nativeContinuous N u:X→ℂ) x a := by
  let P:=fun m:ℕ=>∀w:Native (m+2),∃q:CC,(q:𝓢'(X,ℂ))=∂^{fun i=>b (a i)} w.toDistr ∧
    ⇑q=ᵐ[μ] fun x=>frameJet b (nativeContinuous m w:X→ℂ) x a
  have res:P (N-j+j):=by
    obtain ⟨D,h⟩:=nativeContinuous_frameJet b (N-j) j a
    exact fun w=>⟨physical (N-j+2) (D w),(physical_toDistr _ _).trans (h w).1,(h w).2.2⟩
  exact (congrArg P (Nat.sub_add_cancel hj)).mp res u

/-- Read higher classical representatives in the graph at order `k`; its bounds do not depend on
the extra regularity. -/
theorem classical_energy_graph (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ):
    ∃(D:FrameIndex 3 k→Native k→L[ℂ]CC) (C A:ℝ),0≤C ∧ 0≤A ∧
      (∀α u,(D α u:𝓢'(X,ℂ))=∂^{fun i=>b (α.2 i)} u.toDistr) ∧
      (∀u,‖u‖≤C*∑α,‖D α u‖ ∧ (∑α,‖D α u‖)≤A*‖u‖) ∧
      (∀α,∀N:ℕ,k≤N→∀(hi:Native (N+2)) (lo:Native k),
        lo.toDistr=hi.toDistr→⇑(D α lo)=ᵐ[μ] fun x=>frameJet b (nativeContinuous N hi:X→ℂ) x α.2) ∧
      ∀(α:FrameIndex 3 k),α.1.val+2≤k→∃M:ℝ,0≤M ∧ ∀N:ℕ,k≤N→∀(hi:Native (N+2)) (lo:Native k),
        lo.toDistr=hi.toDistr→∀x,‖frameJet b (nativeContinuous N hi:X→ℂ) x α.2‖≤M*‖lo‖ := by
  obtain ⟨D,ds,⟨C,A,c0,a0,bds⟩,lower⟩:=native_ordered_physical_graph b k
  have realJet (α:FrameIndex 3 k) (N:ℕ) (kn:k≤N) (hi:Native (N+2)) (lo:Native k)
      (eq:lo.toDistr=hi.toDistr):
      ⇑(D α lo)=ᵐ[μ] fun x=>frameJet b (nativeContinuous N hi:X→ℂ) x α.2 := by
    obtain ⟨q,d,rep⟩:=highClassicalJet ((Nat.le_of_lt_succ α.1.isLt).trans kn) b α.2 hi
    have same:D α lo=q:=by
      apply RealRegularization.phys_injective
      change (D α lo:𝓢'(X,ℂ))=(q:𝓢'(X,ℂ))
      rw [ds,eq,d]
    rwa [same]
  refine ⟨D,C,A,c0,a0,ds,bds,realJet,fun α hk=>?_⟩
  obtain ⟨B,rb⟩:=lower α hk
  refine ⟨‖B‖,norm_nonneg _,fun N kn hi lo h=>?_⟩
  have H:α.1.val≤N:=(Nat.le_of_lt_succ α.1.isLt).trans kn
  have D1:Continuous (fun x=>frameJet b (nativeContinuous N hi:X→ℂ) x α.2):=by
    have D2:=(nativeContinuous_contDiff b N hi).continuous_iteratedFDeriv (m:=α.1.val) (by exact_mod_cast H)
    unfold frameJet
    fun_prop
  have v: (fun x=>frameJet b (nativeContinuous N hi:X→ℂ) x α.2)=(B lo:X→ℂ):=
    (D1.ae_eq_iff_eq μ (B lo).continuous).mp ((realJet α N kn hi lo h).symm.trans (rb lo))
  intro x
  rw [congrFun v x]
  exact ((B lo).norm_coe_le_norm x).trans (B.le_opNorm _)

section Coupled
variable {ι:Type*} [Fintype ι]
local notation "volX" => (volume:Measure X)
local notation "Val" => EuclideanSpace ℝ ι
local notation "Piv" => Lp Val 2 volX

/-- Assemble real values from scalar complex components in the physical Euclidean frame. -/
def vectorRealization : (ι→ℂ)→L[ℝ]Val:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i:ι=>Complex.reCLM.comp (ContinuousLinearMap.proj i)))

/-- Real component lifts in Hᴺ⁺² determine one Cᴺ representative and all its classical frame jets. -/
theorem native_vector_representative (b:OrthonormalBasis (Fin 3) ℝ X) (N:ℕ)
    (u:Piv) (h:ι→Native (N+2))
    (rep:IsNativeLift h u) :
    ∃f:X→Val,ContDiff ℝ N f ∧ ⇑u=ᵐ[volX] f ∧ ∀j≤N,∀a:Fin j→Fin 3,∀x i,
      frameJet b (nativeContinuous N (h i):X→ℂ) x a=((frameJet b f x a) i:ℂ) := by
  let F:X→ι→ℂ:=fun x i=>nativeContinuous N (h i) x
  let f:=vectorRealization (ι:=ι) ∘ F
  have sf:ContDiff ℝ N F:=contDiff_pi.2 (fun i=>nativeContinuous_contDiff b N (h i))
  have sm:ContDiff ℝ N f:=vectorRealization.contDiff.comp sf
  have v (i:ι):(fun x=>nativeContinuous N (h i) x)=ᵐ[volX] fun x=>(u x i:ℂ):=
    (nativeContinuous_ae N (h i)).symm.trans (by rw [rep i];exact embed_coordinate_ae i u)
  have frep:⇑u=ᵐ[volX] f:=by
    filter_upwards [eventually_all.2 v] with x hx
    ext i
    change u x i=(F x i).re
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hx i).symm
  let P:=fun i:ι=>Complex.ofRealCLM.comp (EuclideanSpace.proj i:Val→L[ℝ]ℝ)
  have equal (i:ι):P i ∘ f=(nativeContinuous N (h i):X→ℂ):=by
    apply (((P i).continuous.comp sm.continuous).ae_eq_iff_eq volX (nativeContinuous N (h i)).continuous).mp
    filter_upwards [v i,frep] with x ev ef
    change (f x i:ℂ)=nativeContinuous N (h i) x
    rw [←ef];exact ev.symm
  refine ⟨f,sm,frep,fun j hj a x i=>?_⟩
  have sf':ContDiffAt ℝ j f x:=sm.contDiffAt.of_le (by exact_mod_cast hj)
  unfold frameJet
  rw [←equal i,(P i).iteratedFDeriv_comp_left sf' le_rfl]
  rfl

/-- For real finite systems, physical squared jet norms equal the sum of the squared native
component jet norms. -/
theorem native_vector_energy_graph (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ) :
    ∃D:FrameIndex 3 k→Native k→L[ℂ]Lp ℂ 2 volX,
      (∀α u,(D α u:𝓢'(X,ℂ))=∂^{fun i=>b (α.2 i)} u.toDistr) ∧
      (∃C A:ℝ,0≤C ∧ 0≤A ∧ ∀z,‖z‖≤C*∑α,‖D α z‖ ∧ (∑α,‖D α z‖)≤A*‖z‖) ∧
      ∃M:FrameIndex 3 k→ℝ,(∀α,0≤M α) ∧ ∀N:ℕ,k≤N→∀(u:Piv) (h:ι→Native (N+2)) (l:ι→Native k),
      (IsNativeLift h u)→(∀i,(l i).toDistr=(h i).toDistr)→
      ∃f:X→Val,ContDiff ℝ N f ∧ ⇑u=ᵐ[volX] f ∧
        ∀α:FrameIndex 3 k,MemLp (fun x=>frameJet b f x α.2) 2 volX ∧
        (∀i,⇑(D α (l i))=ᵐ[volX] fun x=>((frameJet b f x α.2) i:ℂ)) ∧
        (∫ x,‖frameJet b f x α.2‖^2 ∂volX)=∑i,‖D α (l i)‖^2 ∧
        (α.1.val+2≤k→∀x,‖frameJet b f x α.2‖^2≤(M α)^2*∑i,‖l i‖^2) := by
  classical
  obtain ⟨D,C,A,c0,a0,der,bound,repD,low⟩:=classical_energy_graph b k
  let M:=fun α:FrameIndex 3 k=>if h:α.1.val+2≤k then (low α h).choose else 0
  have m0 (α:FrameIndex 3 k):0≤M α:=by
    by_cases h:α.1.val+2≤k
    · simpa only [M,dite_eq_left h] using (low α h).choose_spec.1
    · simp [M,h]
  refine ⟨D,der,⟨C,A,c0,a0,bound⟩,M,m0,fun N kn u h l hv eq=>?_⟩
  obtain ⟨f,sf,fv,jets⟩:=native_vector_representative b N u h hv
  refine ⟨f,sf,fv,fun α=>?_⟩
  let F:=fun x=>frameJet b f x α.2
  have r (i:ι):⇑(D α (l i))=ᵐ[volX] fun x=>(F x i:ℂ):=
    (repD α N kn (h i) (l i) (eq i)).trans (ae_of_all _ fun x=>jets α.1.val ((Nat.le_of_lt_succ α.1.isLt).trans kn) α.2 x i)
  have fp (i:ι):MemLp (fun x=>F x i) 2 volX:=by
    have re:⇑(takeReal (D α (l i)))=ᵐ[volX] fun x=>F x i:=by
      filter_upwards [Complex.reCLM.coeFn_compLpL (D α (l i)),r i] with x hx hj
      change (takeReal (D α (l i))) x=((D α (l i)) x).re at hx
      rw [hx,hj,Complex.ofReal_re]
    exact (memLp_congr_ae re).1 (Lp.memLp _)
  refine ⟨MemLp.of_eval_piLp fp,r,?_,?_⟩
  swap
  · intro hk x
    rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have lb:‖frameJet b (nativeContinuous N (h i):X→ℂ) x α.2‖≤M α*‖l i‖:=by
      simpa only [M,dite_eq_left hk] using (low α hk).choose_spec.2 N kn (h i) (l i) (eq i) x
    rw [jets α.1.val ((Nat.le_of_lt_succ α.1.isLt).trans kn) α.2 x i,Complex.norm_real] at lb
    exact (pow_le_pow_left₀ (norm_nonneg _) lb 2).trans_eq (mul_pow _ _ _)
  have li (i:ι): (∫x,(F x i)^2 ∂volX)=‖D α (l i)‖^2:=by
    rw [← real_inner_self_eq_norm_sq (D α (l i)),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [r i] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    (∫x,‖F x‖^2 ∂volX)=(∫x,∑i,(F x i)^2 ∂volX):=integral_congr_ae (ae_of_all _ fun x=>EuclideanSpace.real_norm_sq_eq (F x))
    _ = ∑i,∫x,(F x i)^2 ∂volX:=integral_finsetSum Finset.univ fun i _=>(fp i).integrable_sq
    _ = _:=Finset.sum_congr rfl fun i _=>li i
/-- Bounded operators realize the physical spatial jets, with exact coordinate
distributions. Composing them with a differentiable time curve differentiates these jets. -/
theorem physical_jet_operators (b:OrthonormalBasis (Fin 3) ℝ X) (k N:ℕ) (kn:k≤N):
    ∃J:FrameIndex 3 k→(ι→Native (N+2))→L[ℝ]Piv,∀(v:ι→Native (N+2)) (u:Piv),IsNativeLift v u→
    ∃f:X→Val,ContDiff ℝ N f ∧ ⇑u=ᵐ[volX] f ∧ ∀α:FrameIndex 3 k,
      ⇑(J α v)=ᵐ[volX] (fun x=>frameJet b f x α.2) ∧
      ∀i,coordDistr i (J α v)=∂^{fun j=>b (α.2 j)} (coordDistr i u) := by
  obtain ⟨D,ds,_,_,_,graph⟩:=native_vector_energy_graph (ι:=ι) b k
  obtain ⟨L,pl⟩:=lower_native_physical (N+2) k (by omega)
  let proj:(ι→Native (N+2))→L[ℝ](ι→Native k):=
    ContinuousLinearMap.pi fun i:ι=>(L.restrictScalars ℝ).comp (ContinuousLinearMap.proj i)
  let J:=fun α:FrameIndex 3 k=>(assembleNative (ι:=ι) ((D α).restrictScalars ℝ)).comp proj
  refine ⟨J,fun v u rep=>?_⟩
  let lo:=fun i:ι=>L (v i)
  have down(i:ι):(lo i).toDistr=(v i).toDistr:=by
    rw [←physical_toDistr k (lo i),←physical_toDistr (N+2) (v i),pl]
  obtain ⟨f,cf,fr,g⟩:=graph N kn u v lo rep down
  refine ⟨f,cf,fr,fun α=>?_⟩
  have r:⇑(J α v)=ᵐ[volX] fun x=>frameJet b f x α.2:=assembleNative_ae _ lo _ (g α).2.1
  refine ⟨r,fun i=>?_⟩
  have e:coordL2 i (J α v)=D α (lo i):=Lp.ext <|
    (embed_coordinate_ae i (J α v)).trans ((r.fun_comp (fun v:Val=>(v i:ℂ))).trans ((g α).2.1 i).symm)
  change (coordL2 i (J α v):𝓢'(X,ℂ))=_
  rw [e,ds,down,←physical_toDistr (N+2) (v i),rep i]

end Coupled

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
