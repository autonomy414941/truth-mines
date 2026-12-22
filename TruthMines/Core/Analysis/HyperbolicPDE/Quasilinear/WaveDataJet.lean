module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
/-!
# Smooth dependence of the physical wave data lift

The first-order solver takes an independent packed initial state. For the true
second-order equation its displacement, velocity, and framed spatial derivatives
are linked. A smooth, finite spatial-jet substitution controls this physical
lift on one compact input neighborhood, uniformly over all nearby data.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Function Set Filter Finset
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace WaveDataJet
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => EuclideanSpace ℝ (Fin 4)
local notation "V" => EuclideanSpace ℝ
variable {H B:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup B] [NormedSpace ℝ B]
abbrev Levels (H:Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (k:ℕ) := (i:Fin (k+1)) → X [×i.val]→L[ℝ] H
abbrev Space (H:Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (k:ℕ) := X×(Levels H k × Levels H k)
def values (k:ℕ) (f g:X→H) (x:X) : Space H k :=
  (x,(fun i=>iteratedFDeriv ℝ i.val f x,fun i=>iteratedFDeriv ℝ i.val g x))
def truncate {k n:ℕ} (h:k≤n) (p:Space H n) : Space H k :=
  (p.1,(fun i=>p.2.1 (i.castLE (by omega)),fun i=>p.2.2 (i.castLE (by omega))))
theorem truncate_smooth {k n:ℕ} (h:k≤n) : ContDiff ℝ ∞ (truncate (H:=H) h) := by
  exact contDiff_fst.prodMk ((contDiff_pi.2 (fun i=>(contDiff_apply ℝ _ _).comp (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_pi.2 (fun i=>(contDiff_apply ℝ _ _).comp (contDiff_snd.comp contDiff_snd))))
theorem smooth_values {Ω:Set X} (oΩ:IsOpen Ω) {f g:X→H} (sf:ContDiffOn ℝ ∞ f Ω) (sg:ContDiffOn ℝ ∞ g Ω) (k:ℕ) :
    ContDiffOn ℝ ∞ (values k f g) Ω :=
  contDiffOn_id.prodMk ((contDiffOn_pi.2 (fun i x h=>
    ((sf.contDiffAt (oΩ.mem_nhds h)).iteratedFDeriv_right (i:=i.val) (by simp)).contDiffWithinAt)).prodMk
    (contDiffOn_pi.2 (fun i x h=>
    ((sg.contDiffAt (oΩ.mem_nhds h)).iteratedFDeriv_right (i:=i.val) (by simp)).contDiffWithinAt)))
def gradient {k:ℕ} (p:Space H (k+1)) : X→L[ℝ]Space H k :=
  (ContinuousLinearMap.id ℝ X).prod
    ((ContinuousLinearMap.pi fun i=>(p.2.1 i.succ).curryLeft).prod
      (ContinuousLinearMap.pi fun i=>(p.2.2 i.succ).curryLeft))
theorem gradient_smooth (k:ℕ) : ContDiff ℝ ∞ (gradient (H:=H) (k:=k)) := by
  apply contDiff_clm_apply_iff.2
  intro v
  apply contDiff_const.prodMk
  have one (i:Fin (k+1)) : ContDiff ℝ ∞ (fun z:Levels H (k+1)=>(z i.succ).curryLeft v) := by
    let c := (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (i.val+1)=>X) H)
    have z:ContDiff ℝ ∞ (fun p:Levels H (k+1)=>p i.succ) := contDiff_apply ℝ _ _
    exact (c.toContinuousLinearEquiv.contDiff.comp z).clm_apply contDiff_const
  exact (contDiff_pi.2 (fun i=>(one i).comp (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_pi.2 (fun i=>(one i).comp (contDiff_snd.comp contDiff_snd)))
theorem values_derivative {Ω:Set X} (oΩ:IsOpen Ω) {f g:X→H} (sf:ContDiffOn ℝ ∞ f Ω) (sg:ContDiffOn ℝ ∞ g Ω)
    (k:ℕ) {x:X} (hx:x∈Ω) :
    HasFDerivAt (values k f g) (gradient (values (k+1) f g x)) x := by
  have one (v:X→H) (s:ContDiffOn ℝ ∞ v Ω) (i:Fin (k+1)) :
      HasFDerivAt (iteratedFDeriv ℝ i.val v) (iteratedFDeriv ℝ (i.val+1) v x).curryLeft x := by
    have h:=(((s.contDiffAt (oΩ.mem_nhds hx)).iteratedFDeriv_right (i:=i.val) (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at h
    exact h
  exact (hasFDerivAt_id x).prodMk ((hasFDerivAt_pi.2 (one f sf)).prodMk (hasFDerivAt_pi.2 (one g sg)))

/-- A fixed globally smooth function of finitely many physical spatial jets.
The two slots are the initial displacement and velocity, both independently
specified on an arbitrary local open initial domain. -/
structure Symbol (H:Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (k:ℕ)
    (B:Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  eval : Space H k→B
  smooth : ContDiff ℝ ∞ eval
namespace Symbol
def deriv {k:ℕ} (σ:Symbol H k B) : Symbol H (k+1) (X→L[ℝ]B) where
  eval p := (fderiv ℝ σ.eval (truncate (Nat.le_succ k) p)).comp (gradient p)
  smooth := ((σ.smooth.fderiv_right (by simp)).comp (truncate_smooth _)).clm_comp (gradient_smooth _)
theorem deriv_reads {k:ℕ} (σ:Symbol H k B) {Ω:Set X} (oΩ:IsOpen Ω) {f g:X→H}
    (sf:ContDiffOn ℝ ∞ f Ω) (sg:ContDiffOn ℝ ∞ g Ω) {q:X→B}
    (eq:∀x∈Ω,q x=σ.eval (values k f g x)) {x:X} (hx:x∈Ω) :
    fderiv ℝ q x=σ.deriv.eval (values (k+1) f g x) := by
  have same:q=ᶠ[𝓝 x]σ.eval ∘ values k f g := by filter_upwards [oΩ.mem_nhds hx] with y hy using eq y hy
  exact same.fderiv_eq.trans (((σ.smooth.differentiable (by simp) _).hasFDerivAt.comp x
    (values_derivative oΩ sf sg k hx)).fderiv)
def full {k:ℕ} (σ:Symbol H k B) : (j:ℕ) → Symbol H (k+j) (X [×j]→L[ℝ] B)
  | 0 => ⟨(continuousMultilinearCurryFin0 ℝ X B).symm ∘ σ.eval,
      (continuousMultilinearCurryFin0 ℝ X B).symm.toContinuousLinearEquiv.contDiff.comp σ.smooth⟩
  | j+1 => let τ := (full σ j).deriv
    let T := (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (j+1)=>X) B).symm
    ⟨T ∘ τ.eval,T.toContinuousLinearEquiv.contDiff.comp τ.smooth⟩
theorem full_reads {k:ℕ} (σ:Symbol H k B) {Ω:Set X} (oΩ:IsOpen Ω) {f g:X→H}
    (sf:ContDiffOn ℝ ∞ f Ω) (sg:ContDiffOn ℝ ∞ g Ω) {q:X→B}
    (eq:∀x∈Ω,q x=σ.eval (values k f g x)) (j:ℕ) :
    ∀x∈Ω,iteratedFDeriv ℝ j q x=(σ.full j).eval (values (k+j) f g x) := by
  induction j with
  | zero => intro x hx; exact congrArg ((continuousMultilinearCurryFin0 ℝ X B).symm) (eq x hx)
  | succ j ih =>
    intro x hx
    exact congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (j+1)=>X) B).symm
      ((σ.full j).deriv_reads oΩ sf sg ih hx)
end Symbol
/-- Quantitative uniform finite-jet control on an arbitrary compact subset of
the initial domain; the second input is not required to lie on the compact
graph of the reference jet. -/
theorem symbol_jetClose {k:ℕ} (σ:Symbol H k B) {Ω K:Set X} (oΩ:IsOpen Ω)
    (cK:IsCompact K) (sub:K⊆Ω) (r:ℕ) {ε:ℝ} (pe:0<ε) {f g:X→H}
    (sf:ContDiffOn ℝ ∞ f Ω) (sg:ContDiffOn ℝ ∞ g Ω) :
    ∃δ:ℝ,0<δ ∧ ∀(f' g':X→H),ContDiffOn ℝ ∞ f' Ω → ContDiffOn ℝ ∞ g' Ω →
      JetClose K (k+r) δ f f' → JetClose K (k+r) δ g g' →
      JetClose K r ε (fun x=>σ.eval (values k f g x)) (fun x=>σ.eval (values k f' g' x)) := by
  let op : Space H (k+r)→Levels B r :=fun p i=>(σ.full i.val).eval (truncate (by have:=i.isLt;omega) p)
  have sop:ContDiff ℝ ∞ op :=contDiff_pi.2 fun i=>(σ.full i.val).smooth.comp (truncate_smooth _)
  let C:=values (k+r) f g '' K
  have cC:IsCompact C := cK.image_of_continuousOn ((smooth_values oΩ sf sg (k+r)).continuousOn.mono sub)
  obtain ⟨δ,dpos,delta⟩:=Metric.mem_uniformity_dist.mp (cC.uniformContinuousAt_of_continuousAt op
    (fun _ _=>sop.continuous.continuousAt) (Metric.dist_mem_uniformity pe))
  refine ⟨δ,dpos,fun f' g' sf' sg' nf ng j hj x hx=>?_⟩
  let i:Fin (r+1):=⟨j,Finset.mem_range.mp hj⟩
  have xh:=sub hx
  have est:dist (values (k+r) f g x) (values (k+r) f' g' x)<δ := by
    simp only [values,Prod.dist_eq,max_lt_iff,dist_self,dist_pi_lt_iff dpos]
    exact ⟨dpos,fun i=>nf i.val (mem_range.mpr i.isLt) x hx,fun i=>ng i.val (mem_range.mpr i.isLt) x hx⟩
  have both : dist (op (values (k+r) f g x)) (op (values (k+r) f' g' x))<ε :=
    delta est (mem_image_of_mem _ hx)
  have part := (dist_pi_lt_iff pe).1 both i
  rw [σ.full_reads oΩ sf sg (fun _ _=>rfl) j x xh,σ.full_reads oΩ sf' sg' (fun _ _=>rfl) j x xh]
  exact part

open WaveEvolution
/-- One smooth first-jet operation gives the true initial value of the lifted
wave state, including the position-dependent coframe and the actual derivative
of the displacement. -/
def initialSymbol {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (sK:ContDiff ℝ ∞ K) :
    Symbol (V (Fin m)) 1 (EuclideanSpace ℝ (StateIndex m)) := by
  let v := fun p:Space (V (Fin m)) 1=>(p.2.1 0).curry0
  let w := fun p:Space (V (Fin m)) 1=>(p.2.2 0).curry0
  let grad := fun (k:Fin 3) (p:Space (V (Fin m)) 1)=>p.2.1 1 (fun _=>EuclideanSpace.single k (1:ℝ))
  have sv:ContDiff ℝ ∞ v := (continuousMultilinearCurryFin0 ℝ X (V (Fin m))).toContinuousLinearEquiv.contDiff.comp
    ((contDiff_apply ℝ _ 0).comp (contDiff_fst.comp contDiff_snd))
  have sw:ContDiff ℝ ∞ w := (continuousMultilinearCurryFin0 ℝ X (V (Fin m))).toContinuousLinearEquiv.contDiff.comp
    ((contDiff_apply ℝ _ 0).comp (contDiff_snd.comp contDiff_snd))
  have sd (k:Fin 3):ContDiff ℝ ∞ (grad k) :=
    (ContinuousMultilinearMap.apply ℝ (fun _:Fin 1=>X) (V (Fin m)) (fun _=>EuclideanSpace.single k (1:ℝ))).contDiff.comp
      ((contDiff_apply ℝ _ 1).comp (contDiff_fst.comp contDiff_snd))
  have frame:=sK.comp ((initialSlice_smooth.comp contDiff_fst).prodMk sv)
  refine ⟨fun p=>WithLp.toLp 2 (fun i=>match i.1 with
    | none => v p i.2
    | some none => w p i.2
    | some (some j)=>∑ k:Fin 3,K (initialSlice p.1,v p) j k * grad k p i.2),?_⟩
  apply (contDiff_piLp 2).2
  rintro ⟨a,c⟩
  let pr:V (Fin m)→L[ℝ]ℝ := EuclideanSpace.proj c
  cases a with
  | none => exact pr.contDiff.comp sv
  | some a =>
    cases a with
    | none => exact pr.contDiff.comp sw
    | some i =>
      change ContDiff ℝ ∞ (fun p:Space (V (Fin m)) 1=>∑k:Fin 3,K (initialSlice p.1,v p) i k * grad k p c)
      apply ContDiff.sum
      intro k _
      let l:SpatialFrame.Mat 3→L[ℝ]ℝ := (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
      exact (l.contDiff.comp frame).mul (pr.contDiff.comp (sd k))

theorem initialSymbol_reads {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (sK:ContDiff ℝ ∞ K)
    (f g:X→V (Fin m)) {x:X} (df:DifferentiableAt ℝ f x) :
    datum K f g x=(initialSymbol K sK).eval (values 1 f g x) := by
  ext ⟨a,c⟩
  cases a with
  | none => rfl
  | some a =>
    cases a with
    | none => rfl
    | some i =>
      let pr:V (Fin m)→L[ℝ]ℝ:=EuclideanSpace.proj c
      have sc : fderiv ℝ (fun y=>f y c) x=pr.comp (fderiv ℝ f x) := (pr.hasFDerivAt.comp x df.hasFDerivAt).fderiv
      change (∑k:Fin 3,K (initialSlice x,f x) i k * fderiv ℝ (fun y=>f y c) x (EuclideanSpace.single k 1))=
        ∑k:Fin 3,K (initialSlice x,f x) i k * (iteratedFDeriv ℝ 1 f x (fun _=>EuclideanSpace.single k 1)) c
      simp only [sc,iteratedFDeriv_one_apply];rfl
private theorem eq_deriv {Ω:Set X} (oΩ:IsOpen Ω) {f g:X→B} (he:EqOn f g Ω) {x:X} (hx:x∈Ω) (k:ℕ) :
    iteratedFDeriv ℝ k f x=iteratedFDeriv ℝ k g x := by
  have ev:f=ᶠ[𝓝 x]g:=by filter_upwards [oΩ.mem_nhds hx] with y hy using he hy
  exact (ev.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds

/-- A common input radius in the original two Cauchy data, rather than in an
arbitrary independent framed state. Only one extra derivative is lost in the
displacement-to-gradient packing. -/
theorem datum_neighborhood {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (sK:ContDiff ℝ ∞ K)
    {Ω C:Set X} (oΩ:IsOpen Ω) (cC:IsCompact C) (sub:C⊆Ω) (r:ℕ) {ε:ℝ} (pe:0<ε)
    {f g:X→V (Fin m)} (sf:ContDiffOn ℝ ∞ f Ω) (sg:ContDiffOn ℝ ∞ g Ω) :
    ∃δ:ℝ,0<δ ∧ ∀(f' g':X→V (Fin m)),ContDiffOn ℝ ∞ f' Ω → ContDiffOn ℝ ∞ g' Ω →
      JetClose C (1+r) δ f f' → JetClose C (1+r) δ g g' →
      JetClose C r ε (datum K f g) (datum K f' g') := by
  let σ:=initialSymbol K sK
  have e (a b:X→V (Fin m)) (sa:ContDiffOn ℝ ∞ a Ω) :
      EqOn (datum K a b) (fun x=>σ.eval (values 1 a b x)) Ω :=
    fun x hx=>initialSymbol_reads K sK a b ((sa.contDiffAt (oΩ.mem_nhds hx)).differentiableAt (by simp))
  obtain ⟨δ,dp,near⟩:=symbol_jetClose σ oΩ cC sub r pe sf sg
  refine ⟨δ,dp,fun f' g' a b nf ng j hj x hx=>?_⟩
  rw [eq_deriv oΩ (e f g sf) (sub hx) j,eq_deriv oΩ (e f' g' a) (sub hx) j]
  exact near f' g' a b nf ng j hj x hx

theorem datum_convergence {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (sK:ContDiff ℝ ∞ K)
    {Ω:Set X} (oΩ:IsOpen Ω) {f g:ℕ→X→V (Fin m)} {u v:X→V (Fin m)}
    (sf:∀n,ContDiffOn ℝ ∞ (f n) Ω) (sg:∀n,ContDiffOn ℝ ∞ (g n) Ω)
    (su:ContDiffOn ℝ ∞ u Ω) (sv:ContDiffOn ℝ ∞ v Ω)
    (uf:ConvergesSmoothlyOn Ω f u) (ug:ConvergesSmoothlyOn Ω g v) :
    ConvergesSmoothlyOn Ω (fun n=>datum K (f n) (g n)) (datum K u v) := by
  intro j
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact oΩ).2
  intro C sub cC
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hp
  obtain ⟨δ,dp,near⟩:=datum_neighborhood K sK oΩ cC sub j hp su sv
  filter_upwards [uf.eventually_jetClose cC sub (1+j) dp,ug.eventually_jetClose cC sub (1+j) dp] with n nf ng
  exact near _ _ (sf n) (sg n) nf ng j (mem_range.mpr (Nat.lt_succ_self _))

end WaveDataJet
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
