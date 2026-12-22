module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.ClassicalTransport
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
/-! # Universal physical jet symbols for smooth quasilinear evolution -/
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

abbrev StateJet (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ) (f:X→Val) (x:X):FrameIndex 3 k→Val:=
  fun α=>frameJet b f x α.2

/-- A smooth finite-order *universal* spatial jet symbol. Its coefficients
do not depend on which solution (or datum) is being evaluated. -/
structure SpatialSymbol (ι:Type*) [Fintype ι] (k:ℕ) (V:Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  eval : ((ℝ×X)×(FrameIndex 3 k→EuclideanSpace ℝ ι))→V
  smooth : ContDiff ℝ ∞ eval

namespace SpatialSymbol
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
abbrev Space (ι:Type*) [Fintype ι] (k:ℕ) := (ℝ×X)×(FrameIndex 3 k→EuclideanSpace ℝ ι)
def subword {l:ℕ} (le:k≤l) (a:FrameIndex 3 k):FrameIndex 3 l := ⟨⟨a.1.val,by have:=a.1.isLt;omega⟩,a.2⟩
def nextword (d:Fin 3) (a:FrameIndex 3 k):FrameIndex 3 (k+1) :=
  ⟨⟨a.1.val+1,by have:=a.1.isLt;omega⟩,Fin.snoc a.2 d⟩
def truncate {l:ℕ} (h:k≤l) (p:Space ι l):Space ι k := (p.1,fun a=>p.2 (subword h a))
theorem smooth_truncate {l:ℕ} (h:k≤l):ContDiff ℝ ∞ (truncate (ι:=ι) h) :=
  contDiff_fst.prodMk (contDiff_pi.2 (fun a=>(contDiff_apply ℝ _ (subword h a)).comp contDiff_snd))
def directionState (b:Fin 3→X) (d:Fin 3) (p:Space ι (k+1)):Space ι k :=
  (((0:ℝ),b d),fun a=>p.2 (nextword d a))
def spatial (b:Fin 3→X) (σ:SpatialSymbol ι k V) (d:Fin 3):SpatialSymbol ι (k+1) V where
  eval p := (fderiv ℝ σ.eval (truncate (Nat.le_succ k) p)) (directionState b d p)
  smooth := ((σ.smooth.fderiv_right (by simp)).comp (smooth_truncate _)).clm_apply
    (contDiff_const.prodMk (contDiff_pi.2 fun a=>(contDiff_apply ℝ _ (nextword d a)).comp contDiff_snd))

def Reads (σ:SpatialSymbol ι k V) (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ)
    (f:ℝ→X→Val) (q:ℝ→X→V):Prop:=
  ∀t∈I,∀x,q t x=σ.eval ((t,x),StateJet b k (f t) x)

/-- A fixed spatial frame component of a smooth field is smooth. -/
theorem frame_smooth {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b:Fin 3→X) (q:X→W) (sq:ContDiff ℝ ∞ q) {j:ℕ} (a:Fin j→Fin 3):
    ContDiff ℝ ∞ (fun y=>frameJet b q y a):=by
  let E:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>X) W (fun i=>b (a i))
  exact E.contDiff.comp (sq.iteratedFDeriv_right (by simp))
/-- Its physical directional derivative adds exactly one frame direction. -/
theorem frame_dir {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b:Fin 3→X) (q:X→W) (sq:ContDiff ℝ ∞ q) {j:ℕ} (a:Fin j→Fin 3) (d:Fin 3) (x:X):
    fderiv ℝ (fun y=>frameJet b q y a) x (b d)=frameJet b q x (Fin.snoc a d):=by
  have sm:ContDiff ℝ (j+1:ℕ) q:=sq.of_le (by simp)
  exact (directional_frame_commutes b (b d) j q sm a x).trans (differentiated_frameJet b d j q sm x a)

theorem Reads.spatial {σ:SpatialSymbol ι k V} {b:OrthonormalBasis (Fin 3) ℝ X}
    {I:Set ℝ} {f:ℝ→X→Val} {q:ℝ→X→V} (rep:σ.Reads b I f q) (sf:∀t∈I,ContDiff ℝ ∞ (f t)) (d:Fin 3) :
    (σ.spatial b d).Reads b I f (fun t x=>fderiv ℝ (q t) x (b d)) := by
  intro t ti x
  let C:=fun y:X=>((t,y),StateJet b k (f t) y)
  let p:Space ι (k+1):=((t,x),StateJet b (k+1) (f t) x)
  have sC:ContDiff ℝ ∞ C:=(contDiff_const.prodMk contDiff_id).prodMk
    (contDiff_pi.2 (fun a=>frame_smooth b (f t) (sf t ti) a.2))
  have c:C x=truncate (Nat.le_succ k) p:=rfl
  have dc:fderiv ℝ C x (b d)=directionState b d p:=by
    let J:=fun a:FrameIndex 3 k=>fderiv ℝ (fun y=>frameJet b (f t) y a.2) x
    have hd:HasFDerivAt C (((0:X→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ X)).prod (ContinuousLinearMap.pi J)) x:=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).prodMk
        (hasFDerivAt_pi.2 fun a=>(frame_smooth b (f t) (sf t ti) a.2).differentiable (by simp) x |>.hasFDerivAt)
    rw [hd.fderiv]
    refine Prod.ext rfl ?_
    funext a;exact frame_dir b (f t) (sf t ti) a.2 d x
  have eq:q t=σ.eval ∘ C:=funext (rep t ti)
  change fderiv ℝ (q t) x (b d)=fderiv ℝ σ.eval (truncate _ p) (directionState b d p)
  rw [eq,fderiv_comp x (σ.smooth.differentiable (by simp) _) (sC.differentiable (by simp) _)]
  exact congrArg₂ (fun y z=>fderiv ℝ σ.eval y z) c dc

def word (b:Fin 3→X) (σ:SpatialSymbol ι k V) : (j:ℕ)→(Fin j→Fin 3)→SpatialSymbol ι (k+j) V
  | 0,_=>σ
  | j+1,a=>(word b σ j (Fin.init a)).spatial b (a (Fin.last j))

theorem Reads.word {σ:SpatialSymbol ι k V} {b:OrthonormalBasis (Fin 3) ℝ X} {I:Set ℝ}
    {f:ℝ→X→Val} {q:ℝ→X→V} (rep:σ.Reads b I f q) (sf:∀t∈I,ContDiff ℝ ∞ (f t))
    (sq:∀t∈I,ContDiff ℝ ∞ (q t)) (j:ℕ) (a:Fin j→Fin 3):
    (σ.word b j a).Reads b I f (fun t x=>frameJet b (q t) x a) := by
  induction j with
  | zero => simpa only [SpatialSymbol.word,frameJet,iteratedFDeriv_zero_apply] using rep
  | succ j ih =>
    have h:=(ih (Fin.init a)).spatial sf (a (Fin.last j))
    intro t ti x
    have eq:=frame_dir b (q t) (sq t ti) (Fin.init a) (a (Fin.last j)) x
    rw [Fin.snoc_init_self] at eq
    exact eq.symm.trans (h t ti x)

def velocity (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (sa:∀d,ContDiff ℝ ∞ (A d)) (sg:ContDiff ℝ ∞ g):SpatialSymbol ι 1 Val := by
  let z:FrameIndex 3 1:=⟨⟨0,by decide⟩,Fin.elim0⟩
  let d1:=fun d:Fin 3=>(⟨⟨1,by decide⟩,fun _=>d⟩:FrameIndex 3 1)
  let phase:=fun p:Space ι 1=>(p.1,p.2 z)
  have sp:ContDiff ℝ ∞ phase:=contDiff_fst.prodMk ((contDiff_apply ℝ _ z).comp contDiff_snd)
  exact ⟨fun p=>(∑d:Fin 3,A d (phase p) (p.2 (d1 d)))+g (phase p),
    (ContDiff.sum (fun d _=>((sa d).comp sp).clm_apply ((contDiff_apply ℝ _ (d1 d)).comp contDiff_snd))).add (sg.comp sp)⟩
theorem velocity_reads (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (sa:∀d,ContDiff ℝ ∞ (A d)) (sg:ContDiff ℝ ∞ g) (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val):
    (velocity A g sa sg).Reads b I f (fun t=>physicalTransport b A g t (f t)) := by
  intro t ti x
  simp only [velocity,physicalTransport,coefficientPhase,StateJet,frameJet,iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply]

/-- The actual time evolution of each spatial jet. The symbol on the right is
fixed once for the coefficients, independently of the solution and datum. -/
def Evolves (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (f:ℝ→X→Val) (R:SpatialSymbol ι 1 Val) : Prop :=
  ∀(j:ℕ)(a:Fin j→Fin 3),∀t∈I,∀x,
    HasDerivAt (fun s=>frameJet b (f s) x a)
      ((R.word b j a).eval ((t,x),StateJet b (1+j) (f t) x)) t

def timeState (b:Fin 3→X) (R:SpatialSymbol ι 1 Val) (p:Space ι (k+1)):Space ι k :=
  (((1:ℝ),(0:X)),fun a=>(R.word b a.1.val a.2).eval (truncate (by have:=a.1.isLt;omega) p))
theorem smooth_timeState (b:Fin 3→X) (R:SpatialSymbol ι 1 Val):
    ContDiff ℝ ∞ (timeState (k:=k) b R) :=
  contDiff_const.prodMk (contDiff_pi.2 fun a=>(R.word b a.1.val a.2).smooth.comp (smooth_truncate _))
def temporal (b:Fin 3→X) (R:SpatialSymbol ι 1 Val) (σ:SpatialSymbol ι k V):SpatialSymbol ι (k+1) V where
  eval p:=(fderiv ℝ σ.eval (truncate (Nat.le_succ k) p)) (timeState b R p)
  smooth:=((σ.smooth.fderiv_right (by simp)).comp (smooth_truncate _)).clm_apply (smooth_timeState b R)

theorem Reads.temporal {σ:SpatialSymbol ι k V} {R:SpatialSymbol ι 1 Val} {b:OrthonormalBasis (Fin 3) ℝ X}
    {I:Set ℝ} (op:IsOpen I) {f:ℝ→X→Val} {q:ℝ→X→V} (rep:σ.Reads b I f q) (ev:Evolves b I f R):
    (SpatialSymbol.temporal b R σ).Reads b I f (fun t x=>deriv (fun s=>q s x) t) := by
  intro t ti x
  let C:=fun s:ℝ=>((s,x),StateJet b k (f s) x)
  let p:Space ι (k+1):=((t,x),StateJet b (k+1) (f t) x)
  have dc:HasDerivAt C (timeState b R p) t:=by
    exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).prodMk
      (hasDerivAt_pi.2 (fun a=>ev a.1.val a.2 t ti x))
  have eqn:(fun s=>q s x)=ᶠ[𝓝 t] (σ.eval ∘ C):=by
    filter_upwards [op.mem_nhds ti] with s si using rep s si x
  exact (eqn.deriv_eq).trans (((σ.smooth.differentiable (by simp) (C t)).hasFDerivAt.comp_hasDerivAt t dc).deriv)

def assemble (b:OrthonormalBasis (Fin 3) ℝ X) (v:V) (w:Fin 3→V) : (ℝ×X)→L[ℝ]V :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).coprod (b.toBasis.constrL w)

def differential (b:OrthonormalBasis (Fin 3) ℝ X) (R:SpatialSymbol ι 1 Val) (σ:SpatialSymbol ι k V):
    SpatialSymbol ι (k+1) ((ℝ×X)→L[ℝ]V) where
  eval p:=assemble b ((SpatialSymbol.temporal b R σ).eval p) (fun d=>(σ.spatial b d).eval p)
  smooth:=by
    apply contDiff_clm_apply_iff.2
    intro y
    change ContDiff ℝ ∞ (fun p=>y.1 • (SpatialSymbol.temporal b R σ).eval p+b.toBasis.constrL (fun d=>(σ.spatial b d).eval p) y.2)
    simp only [Module.Basis.constrL_apply]
    exact (contDiff_const.smul (SpatialSymbol.temporal b R σ).smooth).add (ContDiff.sum (fun d _=>contDiff_const.smul (σ.spatial b d).smooth))

private theorem assemble_from_directions (b:OrthonormalBasis (Fin 3) ℝ X) (L:(ℝ×X)→L[ℝ]V) (v:V) (w:Fin 3→V)
    (time:L (1,0)=v) (space:∀i,L (0,b i)=w i) : L=assemble b v w := by
  have base : (L.comp (ContinuousLinearMap.inr ℝ ℝ X)).toLinearMap=(b.toBasis.constrL w).toLinearMap:=by
    apply b.toBasis.ext
    intro i
    exact (space i).trans (Module.Basis.constrL_basis b.toBasis w i).symm
  apply ContinuousLinearMap.ext
  intro y
  have d1:L (y.1,0)=y.1 • v:=by
    rw [←time,←map_smul];congr 1;ext <;> simp
  have d2:L (0,y.2)=b.toBasis.constrL w y.2:=LinearMap.congr_fun base _
  change L y=y.1 • v+b.toBasis.constrL w y.2
  calc L y=L ((y.1,0)+(0,y.2)):=by simp
       _=_:=by rw [map_add,d1,d2]

theorem Reads.differential {σ:SpatialSymbol ι k V} {R:SpatialSymbol ι 1 Val} {b:OrthonormalBasis (Fin 3) ℝ X}
    {I:Set ℝ} (op:IsOpen I) {f:ℝ→X→Val} {q:ℝ→X→V} (rep:σ.Reads b I f q) (ev:Evolves b I f R)
    (sf:∀t∈I,ContDiff ℝ ∞ (f t)) (sq:DifferentiableOn ℝ (fun p:ℝ×X=>q p.1 p.2) (I×ˢuniv)):
    (SpatialSymbol.differential b R σ).Reads b I f (fun t x=>fderiv ℝ (fun p:ℝ×X=>q p.1 p.2) (t,x)) := by
  intro t ti x
  let p:Space ι (k+1):=((t,x),StateJet b (k+1) (f t) x)
  let L:=fderiv ℝ (fun p:ℝ×X=>q p.1 p.2) (t,x)
  have hL:HasFDerivAt (fun p:ℝ×X=>q p.1 p.2) L (t,x):=(sq (t,x) ⟨ti,mem_univ _⟩).differentiableAt ((op.prod isOpen_univ).mem_nhds ⟨ti,mem_univ _⟩) |>.hasFDerivAt
  have time : L (1,0)=(SpatialSymbol.temporal b R σ).eval p:=by
    have dt:=hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact dt.deriv.symm.trans (rep.temporal op ev t ti x)
  have space (i:Fin 3):L (0,b i)=(σ.spatial b i).eval p:=by
    have dh:=hL.comp x (hasFDerivAt_prodMk_right t x)
    change L (0,b i)=_
    have h : (fderiv ℝ (q t) x) (b i)=L (0,b i):=congrArg (fun d:X→L[ℝ]V=>d (b i)) dh.fderiv
    exact h.symm.trans (rep.spatial sf i t ti x)
  exact assemble_from_directions b L _ _ time space

/-- All actual spacetime Fréchet derivatives can be read from finite spatial
jets through symbols that only depend on the original evolution law. -/
def composeCLM {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L:V→L[ℝ]W) (σ:SpatialSymbol ι k V) :
    SpatialSymbol ι k W := ⟨L ∘ σ.eval,L.contDiff.comp σ.smooth⟩
def value : SpatialSymbol ι 0 Val := by
  let z:FrameIndex 3 0:=⟨0,Fin.elim0⟩
  exact ⟨fun p=>p.2 z,(contDiff_apply ℝ _ z).comp contDiff_snd⟩
def classicalJet (b:OrthonormalBasis (Fin 3) ℝ X) (R:SpatialSymbol ι 1 Val) :
    (n:ℕ)→SpatialSymbol ι n ((ℝ×X) [×n]→L[ℝ] Val)
  | 0=> composeCLM (continuousMultilinearCurryFin0 ℝ (ℝ×X) Val).symm.toContinuousLinearEquiv.toContinuousLinearMap value
  | n+1=>composeCLM (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>(ℝ×X)) Val).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (differential b R (classicalJet b R n))

theorem classicalJet_reads (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ) (op:IsOpen I) (f:ℝ→X→Val)
    (R:SpatialSymbol ι 1 Val) (ev:Evolves b I f R) (sf:∀t∈I,ContDiff ℝ ∞ (f t))
    (jf:ContDiffOn ℝ ∞ (fun p:ℝ×X=>f p.1 p.2) (I×ˢ(Set.univ:Set X))) (n:ℕ):
    (classicalJet b R n).Reads b I f (fun t x=>iteratedFDeriv ℝ n (fun p:ℝ×X=>f p.1 p.2) (t,x)) := by
  induction n with
  | zero =>
    intro t ti x
    rw [iteratedFDeriv_zero_eq_comp]
    apply congrArg (fun v:Val=>(continuousMultilinearCurryFin0 ℝ (ℝ×X) Val).symm v)
    rfl
  | succ n ih =>
    let G:=fun p:ℝ×X=>iteratedFDeriv ℝ n (fun p:ℝ×X=>f p.1 p.2) p
    have s:DifferentiableOn ℝ G (I×ˢ(Set.univ:Set X)):=by
      intro p hp
      have h:ContDiffAt ℝ ∞ (fun p:ℝ×X=>f p.1 p.2) p:=(jf p hp).contDiffAt ((op.prod isOpen_univ).mem_nhds hp)
      exact ((h.iteratedFDeriv_right (m:=1) (i:=n) (by simp)).differentiableAt (by simp)).differentiableWithinAt
    intro t ti x
    exact congrArg (fun L:(ℝ×X)→L[ℝ]((ℝ×X) [×n]→L[ℝ] Val)=>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>(ℝ×X)) Val).symm L) (ih.differential op ev sf s t ti x)

private theorem continuous_symbol_on_limit {α β γ:Type*} [TopologicalSpace α] [UniformSpace β] [UniformSpace γ]
    (Ω:Set α) (U:ℕ→α→β) (u:α→β) (cu:ContinuousOn u Ω) (h:TendstoLocallyUniformlyOn U u atTop Ω)
    (φ:β→γ) (cφ:Continuous φ):TendstoLocallyUniformlyOn (fun n=>φ ∘ U n) (φ ∘ u) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at h ⊢
  intro p hp
  have left:Tendsto (fun z:ℕ×α=>u z.2) (atTop ×ˢ 𝓝[Ω] p) (𝓝 (u p)):=(cu p hp).tendsto.comp tendsto_snd
  have right:=left.congr_uniformity (h p hp)
  exact (tendsto_right_nhds_uniformity.comp ((cφ.tendsto _).comp left)).uniformity_trans
    (tendsto_left_nhds_uniformity.comp ((cφ.tendsto _).comp right))

/-- Locally uniform convergence of every full spacetime Fréchet derivative follows
from physical spatial-jet convergence and the same actual evolution law. No
uniform Lipschitz bound on the finite-jet symbols is assumed. -/
theorem spacetime_jet_convergence {η:Type*} (b:OrthonormalBasis (Fin 3) ℝ X) (I:Set ℝ)
    (op:IsOpen I) (f:η→ℝ→X→Val) (s:ℕ→η) (c:η) (R:SpatialSymbol ι 1 Val)
    (ev:∀a,Evolves b I (f a) R)
    (sf:∀a t,t∈I→ContDiff ℝ ∞ (f a t))
    (jf:∀a,ContDiffOn ℝ ∞ (fun p:ℝ×X=>f a p.1 p.2) (I×ˢuniv))
    (cc:∀(j:ℕ)(a:Fin j→Fin 3),ContinuousOn (fun p:ℝ×X=>frameJet b (f c p.1) p.2 a) (I×ˢuniv))
    (conv:∀(j:ℕ)(a:Fin j→Fin 3),TendstoUniformlyOn (fun n (p:ℝ×X)=>frameJet b (f (s n) p.1) p.2 a)
      (fun p=>frameJet b (f c p.1) p.2 a) atTop (I×ˢuniv)) (n:ℕ):
    TendstoLocallyUniformlyOn (fun m=>iteratedFDeriv ℝ n (fun p:ℝ×X=>f (s m) p.1 p.2))
      (iteratedFDeriv ℝ n (fun p:ℝ×X=>f c p.1 p.2)) atTop (I×ˢuniv) := by
  let O:=I×ˢ(Set.univ:Set X)
  let Z:=fun a:η=>fun p:ℝ×X=>(p,StateJet b n (f a p.1) p.2)
  let σ:=classicalJet b R n
  have zc:ContinuousOn (Z c) O:=continuousOn_id.prodMk (continuousOn_pi.2 fun a=>cc a.1.val a.2)
  have same:TendstoUniformlyOn (fun (_:ℕ) (p:ℝ×X)=>p) id atTop O:=by
    exact Metric.tendstoUniformlyOn_iff.2 (fun ε ep=>.of_forall (fun _ p _=>by simpa only [id_eq,dist_self] using ep))
  have jconv:TendstoUniformlyOn (fun m (p:ℝ×X)=>StateJet b n (f (s m) p.1) p.2)
      (fun p=>StateJet b n (f c p.1) p.2) atTop O:=uniform_tuple_on O (fun a=>conv a.1.val a.2)
  have raw:=continuous_symbol_on_limit O (fun m=>Z (s m)) (Z c) zc (same.tendstoLocallyUniformlyOn.prodMk jconv.tendstoLocallyUniformlyOn) σ.eval σ.smooth.continuous
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at raw ⊢
  intro p hp
  apply (raw p hp).congr'
  have inside:∀ᶠ z:ℕ×(ℝ×X) in atTop ×ˢ 𝓝[O] p,z.2∈O:=tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [inside] with z hz
  let reads:=fun a:η=>classicalJet_reads b I op (f a) R (ev a) (sf a) (jf a) n z.2.1 hz.1 z.2.2
  exact Prod.ext (reads c).symm (reads (s z.1)).symm

end SpatialSymbol

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
