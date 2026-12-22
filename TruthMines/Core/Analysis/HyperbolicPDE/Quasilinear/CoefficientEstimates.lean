module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SobolevProducts
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Constant-background localization and tame higher chain-rule estimates -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Function Finset Set Topology MeasureTheory
open scoped ContDiff
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

private theorem blockPair_le {k:ℕ} (c:OrderedFinpartition k) {i j:Fin c.length} (h:i≠j) :
    c.partSize i + c.partSize j ≤ k := by
  have tot : (∑ m,c.partSize m)=k := by simpa using c.sum_sigma_eq_sum (fun _=>(1:ℕ))
  have sub : ({i,j}: Finset (Fin c.length)) ⊆ univ := subset_univ _
  have p: (∑ m ∈ ({i,j}:Finset (Fin c.length)),c.partSize m)≤∑ m,c.partSize m :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
  have no : i∉({j}:Finset (Fin c.length)) := by simpa only [Finset.mem_singleton] using h
  rw [sum_insert no,sum_singleton,tot] at p
  exact p

private theorem one_high_factor {k l:ℕ} (sharp:k<2*(l+1)) (c:OrderedFinpartition k)
    (a:Fin c.length→ℝ) (a0:∀ i,0≤a i) (B H:ℝ) (b1:1≤B) (h1:1≤H)
    (low:∀i,c.partSize i≤l→a i≤B) (high:∀i,a i≤H) :
    (∏ i,a i)≤ B^k*H := by
  classical
  have lepow (s:Finset (Fin c.length)) (hs:∀ i∈s,a i≤B) : (∏ i∈s,a i)≤B^k := by
    have z : (∏ i∈s,a i)≤ ∏ _i∈s,B := prod_le_prod₀ (fun i _=>a0 _) hs
    rw [prod_const] at z
    exact z.trans (pow_le_pow_right₀ b1 ((Finset.card_le_card (subset_univ s)).trans (by simpa using c.length_le)))
  by_cases ex : ∃ i,l<c.partSize i
  · obtain ⟨i,hi⟩:=ex
    have x : ∀j∈univ.erase i,a j≤B := by
      intro j hj
      have ji : j≠i := (mem_erase.1 hj).1
      have su:=blockPair_le c ji
      apply low
      omega
    rw [←prod_erase_mul _ _ (mem_univ i)]
    exact mul_le_mul (lepow _ x) (high i) (a0 _) (by positivity)
  · have x : ∀i:Fin c.length,c.partSize i≤l := by simpa only [not_exists,not_lt] using ex
    exact (lepow univ (fun i _=>low _ (x i))).trans (le_mul_of_one_le_right (by positivity) h1)

variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A directional jet in a specified finite spatial frame. -/
def frameJet {n j:ℕ} (frame:Fin n→E) (f:E→F) (x:E) (indices:Fin j→Fin n) : F :=
  iteratedFDeriv ℝ j f x (fun i=>frame (indices i))

/-- The multiindices of order at most k in a finite coordinate frame, including order zero. -/
abbrev FrameIndex (n k:ℕ) := (s:Fin (k+1)) × (Fin s.val→Fin n)

/-- Total physical energy through order k, including the value. -/
def frameEnergy {n:ℕ} (b:Fin n→EuclideanSpace ℝ (Fin 3))
    (f:EuclideanSpace ℝ (Fin 3)→F) (k:ℕ):ℝ:=
  ∑α:FrameIndex n k,∫x,‖frameJet b f x α.2‖^2

/-- All the classical frame jets through order k are actual L² fields. -/
abbrev SquareIntegrableJets {n:ℕ} (b:Fin n→EuclideanSpace ℝ (Fin 3))
    (f:EuclideanSpace ℝ (Fin 3)→F) (k:ℕ):Prop:=
  ∀q≤k,∀a:Fin q→Fin n,MemLp (fun x=>frameJet b f x a) 2 volume

/-- In the higher chain rule at most one block exceeds `l`. Thus the high-jet bound enters
linearly. -/
theorem tame_frame_composition {n k l:ℕ} (sharp:k<2*(l+1)) {f:E→F} {g:F→G} {x:E}
    (frame:Fin n→E) (rg:ContDiffAt ℝ k g (f x)) (rf:ContDiffAt ℝ k f x)
    (C B H:ℝ) (c0:0≤C) (b1:1≤B) (h1:1≤H) (outer:∀j≤k,‖iteratedFDeriv ℝ j g (f x)‖≤C)
    (low:∀j≤l,∀v:Fin j→Fin n,‖frameJet frame f x v‖≤B)
    (high:∀j≤k,∀v:Fin j→Fin n,‖frameJet frame f x v‖≤H) (v:Fin k→Fin n) :
    ‖frameJet frame (g ∘ f) x v‖≤((Fintype.card (OrderedFinpartition k):ℝ)*C*B^k)*H := by
  classical
  unfold frameJet
  rw [iteratedFDeriv_comp rg rf le_rfl]
  let ds:=fun i=>frame (v i)
  change ‖(∑c:OrderedFinpartition k, (ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition
      (ftaylorSeries ℝ f x) c) ds‖≤ _
  rw [_root_.sum_apply]
  apply (norm_sum_le _ _).trans
  have term (c:OrderedFinpartition k) :
      ‖((ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c) ds‖≤C*(B^k*H) := by
    let z:=fun i=>frameJet frame f x (v ∘ c.emb i)
    have e : ((ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c) ds =
        iteratedFDeriv ℝ c.length g (f x) z := rfl
    rw [e]
    have hprod:=one_high_factor sharp c (fun i=>‖z i‖) (fun _=>norm_nonneg _) B H b1 h1
      (fun i h=>low _ h _) (fun i=>high _ (c.partSize_le i) _)
    exact ((iteratedFDeriv ℝ c.length g (f x)).le_opNorm z).trans
      (mul_le_mul (outer _ c.length_le) hprod (prod_nonneg (fun _ _=>norm_nonneg _)) c0)
  have z:=sum_le_sum (s:=(univ:Finset (OrderedFinpartition k))) (fun c _=>term c)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,frameJet] using z

private theorem one_add_sum_sq {ι:Type*} [Fintype ι] (a:ι→ℝ) :
    (1+∑i,a i)^2≤2*(1+(Fintype.card ι:ℝ)*∑i,a i^2) := by
  have c : (∑i,a i)^2≤(Fintype.card ι:ℝ)*∑i,a i^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a))
  nlinarith [sq_nonneg ((∑i,a i)-1)]

private theorem continuous_frameJet {n j:ℕ} (frame:Fin n→E) {f:E→F} (sf:ContDiff ℝ j f)
    (α:Fin j→Fin n) : Continuous (fun x=>frameJet frame f x α) := by
  have c : Continuous (iteratedFDeriv ℝ j f) := sf.continuous_iteratedFDeriv le_rfl
  unfold frameJet
  fun_prop

open TemperedDistribution
open scoped BesselPotentialSpace SchwartzMap InnerProductSpace
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)

/-- The operator norm is bounded by the sum of the norms of all entries in an orthonormal frame. -/
theorem norm_multilinear_le_sum_frame {D G:Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {d k:ℕ} (b:OrthonormalBasis (Fin d) ℝ D) (T:ContinuousMultilinearMap ℝ (fun _:Fin k=>D) G) :
    ‖T‖ ≤ ∑α:Fin k→Fin d,‖T (fun i=>b (α i))‖ := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (sum_nonneg (fun _ _=>norm_nonneg _))
  intro u
  let c:=fun (i:Fin k) (j:Fin d)=>b.repr (u i) j
  have coeff (i:Fin k) (j:Fin d) : ‖c i j‖≤‖u i‖ := by
    rw [show c i j=inner ℝ (b j) (u i) by exact b.repr_apply_apply _ _]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one,one_mul])
  have sumT : T u=∑α:Fin k→Fin d,(∏i,c i (α i)) • T (fun i=>b (α i)) := by
    have ex : u=(fun i=>∑j,c i j • b j):=funext (fun i=>(b.sum_repr (u i)).symm)
    calc
      T u=T (fun i=>∑j,c i j • b j):=congrArg T ex
      _ = ∑α:Fin k→Fin d,T (fun i=>c i (α i) • b (α i)):=T.map_sum _
      _ = _:=sum_congr rfl (fun α _=>T.map_smul_univ _ _)
  rw [sumT,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro α _
  rw [norm_smul,norm_prod,mul_comm]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>coeff i (α i))) (norm_nonneg _)

theorem operator_bound_of_frame {D G:Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d k:ℕ} (b:OrthonormalBasis (Fin d) ℝ D)
    (T:ContinuousMultilinearMap ℝ (fun _:Fin k=>D) G) {M:ℝ}
    (h:∀a:Fin k→Fin d,‖T (fun i=>b (a i))‖≤M):‖T‖≤(Fintype.card (Fin k→Fin d):ℝ)*M := by
  apply (norm_multilinear_le_sum_frame b T).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun a _=>h a)

theorem norm_frame_le_operator {D G:Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d k:ℕ} (b:OrthonormalBasis (Fin d) ℝ D)
    (T:ContinuousMultilinearMap ℝ (fun _:Fin k=>D) G) (a:Fin k→Fin d):
    ‖T (fun i=>b (a i))‖≤‖T‖:=by
  simpa only [b.orthonormal.norm_eq_one,prod_const_one,mul_one] using T.le_opNorm (fun i=>b (a i))

section SpatialPhase
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The spacetime-state map at a fixed time; the spatial coordinate is not
treated as a global Sobolev function. -/
def coefficientPhase (t:ℝ) (u:X→V) (x:X) : (ℝ×X)×V := ((t,x),u x)

/-- Uniform operator norms of the symbol derivatives on the actual phase graph. -/
abbrev PhaseSymbolBound (K:Set X) (t:ℝ) (f:X→V) (g:((ℝ×X)×V)→W) (k:ℕ) (D:ℝ):Prop :=
  ∀x∈K,∀j≤k,‖iteratedFDeriv ℝ j g (coefficientPhase t f x)‖≤D

/-- Pointwise and integrated spatial bounds use exactly the same ordered frame words. -/
abbrev FrameBoundOn (K:Set X) (b:Fin 3→X) (f:X→V) (k:ℕ) (B:ℝ):Prop :=
  ∀x∈K,∀j≤k,∀a:Fin j→Fin 3,‖frameJet b f x a‖≤B

abbrev FrameEnergyBoundOn (K:Set X) (b:Fin 3→X) (f:X→V) (k:ℕ) (E:ℝ):Prop :=
  ∀j≤k,∀a:Fin j→Fin 3,(∫x in K,‖frameJet b f x a‖^2 ∂μ)≤E

private theorem phaseJet_parts (t:ℝ) (u:X→V) (j:ℕ) (hu:ContDiff ℝ j u)
    (b:Fin 3→X) (x:X) (a:Fin j→Fin 3) :
    frameJet b (coefficientPhase t u) x a=
      ((frameJet b (fun _:X=>t) x a,frameJet b (id:X→X) x a),frameJet b u x a) := by
  let c:X→ℝ:=fun _=>t
  let pos:X→ℝ×X:=fun y=>(c y,id y)
  have hc:ContDiff ℝ j c:=contDiff_const
  have hp:ContDiff ℝ j pos:=hc.prodMk contDiff_id
  have p1:=iteratedFDeriv_prodMk (x:=x) (f:=pos) (g:=u) hp.contDiffAt hu.contDiffAt (i:=j) le_rfl
  have p2:iteratedFDeriv ℝ j pos x=(iteratedFDeriv ℝ j c x).prod (iteratedFDeriv ℝ j (id:X→X) x):=
    iteratedFDeriv_prodMk (f:=c) (g:=id) hc.contDiffAt contDiffAt_id (i:=j) le_rfl
  change (iteratedFDeriv ℝ j (fun y=>(pos y,u y)) x) _=_
  rw [p1,p2]
  rfl

private theorem constJet_le (t:ℝ) (j:ℕ) (b:Fin 3→X) (x:X) (a:Fin j→Fin 3) :
    ‖frameJet b (fun _:X=>t) x a‖≤|t| := by
  cases j with
  | zero => simp [frameJet,iteratedFDeriv_zero_apply,Real.norm_eq_abs]
  | succ j => simp [frameJet,iteratedFDeriv_const_of_ne]

private theorem phase_background_bound (K:Set X) (ck:IsCompact K) (b:Fin 3→X) (k:ℕ) (T:ℝ) :
    ∃P:ℝ,1≤P ∧ T≤P ∧ ∀(j:ℕ),j≤k→∀a:Fin j→Fin 3,∀x∈K,
      ‖frameJet b (id:X→X) x a‖≤P := by
  classical
  have cc (α:FrameIndex 3 k) : Continuous (fun x:X=>‖frameJet b (id:X→X) x α.2‖):=by
    have cd:Continuous (iteratedFDeriv ℝ α.1.val (id:X→X)):=
      (contDiff_id (𝕜:=ℝ) (n:=(α.1.val:ℕ∞ω))).continuous_iteratedFDeriv le_rfl
    unfold frameJet
    fun_prop
  choose M m using (fun α:FrameIndex 3 k=>ck.bddAbove_image (cc α).continuousOn)
  let P:=1+|T|+∑α,|M α|
  have m0:0≤∑α,|M α|:=sum_nonneg fun _ _=>abs_nonneg _
  refine ⟨P,by dsimp [P];linarith [abs_nonneg T],by dsimp [P];linarith [le_abs_self T],?_⟩
  intro j hj a x hx
  let α:FrameIndex 3 k:=⟨⟨j,Nat.lt_succ_of_le hj⟩,a⟩
  have hb:‖frameJet b (id:X→X) x a‖≤M α:=m α ⟨x,hx,rfl⟩
  have hs:=single_le_sum (s:=univ) (f:=fun β:FrameIndex 3 k=>|M β|) (fun _ _=>abs_nonneg _) (mem_univ α)
  dsimp only [P]
  linarith [le_abs_self (M α),abs_nonneg T]

private theorem order_sum_bound (n:ℕ) (f:ℕ→ℝ) (j:ℕ) (hj:j≤n):
    f j≤∑s:Fin (n+1),|f s.val| := by
  let i:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  have q:=single_le_sum (s:=univ) (f:=fun s:Fin (n+1)=>|f s.val|)
    (fun s _=>abs_nonneg (f s.val)) (mem_univ i)
  exact (le_abs_self (f j)).trans q

/-- Turning a pointwise, linear-in-the-highest-jet bound into quadratic
energy requires only this single compact L² estimate. -/
theorem integrated_tame_jet {K:Set X} (ck:IsCompact K) (b:Fin 3→X) (k:ℕ) (C:ℝ) :
    ∃L:ℝ,0≤L ∧ ∀(f:X→V) (q:X→ℝ),ContDiff ℝ k f→Continuous q→(∀x,0≤q x)→
    (∀x∈K,∀H:ℝ,1≤H→(∀j≤k,∀a:Fin j→Fin 3,‖frameJet b f x a‖≤H)→q x≤C*H)→
    ∀E:ℝ,0≤E→FrameEnergyBoundOn K b f k E→
      (∫x in K,(q x)^2 ∂μ)≤L*(1+E) := by
  classical
  let n:ℝ:=Fintype.card (FrameIndex 3 k)
  have n0:0≤n:=Nat.cast_nonneg _
  have v0:0≤(μ).real K:=ENNReal.toReal_nonneg
  refine ⟨C^2*2*((μ).real K+n^2),by positivity,fun f q sf cq q0 point E e0 high=>?_⟩
  let a:=fun (x:X) (α:FrameIndex 3 k)=>‖frameJet b f x α.2‖
  have ca(α:FrameIndex 3 k):Continuous (fun x=>(a x α)^2):=
    (continuous_frameJet b (sf.of_le (by exact_mod_cast Nat.le_of_lt_succ α.1.isLt)) α.2).norm.pow 2
  have ia(α:FrameIndex 3 k):IntegrableOn (fun x=>(a x α)^2) K μ:=(ca α).continuousOn.integrableOn_compact ck
  have is:IntegrableOn (fun x=>∑α,(a x α)^2) K μ:=
    (continuous_finsetSum _ (fun α _=>ca α)).continuousOn.integrableOn_compact ck
  have ic:IntegrableOn (fun _:X=>(1:ℝ)) K μ:=continuousOn_const.integrableOn_compact ck
  have pt(x:X)(hx:x∈K):(q x)^2≤C^2*2*(1+n*∑α,(a x α)^2):=by
    have pos:0≤∑α,a x α:=sum_nonneg (fun _ _=>norm_nonneg _)
    have h:=point x hx (1+∑α,a x α) (by linarith) (fun j hj w=>by
      let α:FrameIndex 3 k:=⟨⟨j,Nat.lt_succ_of_le hj⟩,w⟩
      exact (single_le_sum (s:=univ) (f:=a x) (fun _ _=>norm_nonneg _) (mem_univ α)).trans (le_add_of_nonneg_left zero_le_one))
    calc
      _ ≤ (C*(1+∑α,a x α))^2:=pow_le_pow_left₀ (q0 x) h 2
      _ = C^2*(1+∑α,a x α)^2:=mul_pow _ _ _
      _ ≤ _:=((mul_le_mul_of_nonneg_left (one_add_sum_sq (a x)) (sq_nonneg C))).trans_eq (by ring)
  have iq:IntegrableOn (fun x=>(q x)^2) K μ:=(cq.pow 2).continuousOn.integrableOn_compact ck
  have h:=setIntegral_mono_on iq
    ((ic.add (is.const_mul n)).const_mul (C^2*2)) ck.measurableSet pt
  change _≤∫x in K,C^2*2*(1+n*∑α,(a x α)^2) ∂μ at h
  rw [integral_const_mul,integral_add ic (is.const_mul n),setIntegral_const,smul_eq_mul,mul_one,
    integral_const_mul,integral_finsetSum _ (fun α _=>ia α)] at h
  have sm:(∑α:FrameIndex 3 k,∫x in K,(a x α)^2 ∂μ)≤n*E:=by
    simpa only [n,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun (α:FrameIndex 3 k) _=>high α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2)
  apply h.trans
  calc
    _ ≤ C^2*2*((μ).real K+n*(n*E)):=by gcongr
    _ ≤ _:=by nlinarith only [mul_nonneg (sq_nonneg C) (mul_nonneg v0 e0),
      mul_nonneg (sq_nonneg C) (sq_nonneg n)]

/-- A single pointwise high-jet estimate for all coefficient derivatives:
the large factor occurs only once in each Faà di Bruno term. -/
theorem phase_operator_tame {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (sharp:k<2*(l+1)) (T D B:ℝ):
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(u:X→V) (g:((ℝ×X)×V)→W),
    ContDiff ℝ k u→ContDiff ℝ k g→PhaseSymbolBound K t u g k D→
    FrameBoundOn K b u l B→∀j≤k,∀x∈K,∀H:ℝ,1≤H→
    (∀i≤j,∀a:Fin i→Fin 3,‖frameJet b u x a‖≤H)→
    ‖iteratedFDeriv ℝ j (g ∘ coefficientPhase t u) x‖≤C*H := by
  classical
  obtain ⟨P,p1,tp,idb⟩:=phase_background_bound K ck b k T
  let M:=max P B
  let d:=max D 0
  let F:=fun j:ℕ=>(Fintype.card (Fin j→Fin 3):ℝ)*
    ((Fintype.card (OrderedFinpartition j):ℝ)*d*M^j)*P
  refine ⟨∑i:Fin (k+1),|F i.val|,sum_nonneg (fun _ _=>abs_nonneg _),
    fun t ht u g su sg out low j hj x hx H h1 high=>?_⟩
  have p0:0≤P:=zero_le_one.trans p1
  have h0:0≤H:=zero_le_one.trans h1
  have jreg:(j:ℕ∞ω)≤k:=by exact_mod_cast hj
  have sf:ContDiff ℝ j (coefficientPhase t u):=(contDiff_const.prodMk contDiff_id).prodMk (su.of_le jreg)
  have loc(i:ℕ)(il:i≤j)(a:Fin i→Fin 3) {S:ℝ} (ps:P≤S)(us:‖frameJet b u x a‖≤S):
      ‖frameJet b (coefficientPhase t u) x a‖≤S:=by
    rw [phaseJet_parts t u i (su.of_le (by exact_mod_cast il.trans hj)),Prod.norm_def,Prod.norm_def]
    exact max_le ((max_le ((constJet_le t i b x a).trans (ht.trans tp)) (idb i (il.trans hj) a x hx)).trans ps) us
  have bound(a:Fin j→Fin 3):‖frameJet b (g ∘ coefficientPhase t u) x a‖≤
      ((Fintype.card (OrderedFinpartition j):ℝ)*d*M^j)*(P*H):=by
    apply tame_frame_composition (l:=min l j) (by have:=hj; omega) b
      (sg.of_le jreg).contDiffAt sf.contDiffAt d M (P*H) (le_max_right _ _) (p1.trans (le_max_left _ _))
      (one_le_mul_of_one_le_of_one_le p1 h1) (fun i hi=>(out x hx i (hi.trans hj)).trans (le_max_left _ _))
    · exact fun i hi a=>loc i (hi.trans (min_le_right ..)) a (le_max_left _ _)
        ((low x hx i (hi.trans (min_le_left ..)) a).trans (le_max_right _ _))
    · exact fun i hi a=>loc i hi a (le_mul_of_one_le_right p0 h1)
        ((high i hi a).trans (le_mul_of_one_le_left h0 p1))
  have op:=operator_bound_of_frame b (iteratedFDeriv ℝ j (g ∘ coefficientPhase t u) x) bound
  exact op.trans ((show _=F j*H by dsimp [F];ring).le.trans
    (mul_le_mul_of_nonneg_right (order_sum_bound k F j hj) h0))

/-- The same bound is genuinely uniform on lower jets, with no high-norm dependence. -/
theorem coefficient_phase_low {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X) (l:ℕ)
    (T D B:ℝ) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(u:X→V) (g:((ℝ×X)×V)→W),
      ContDiff ℝ l u→ContDiff ℝ l g→PhaseSymbolBound K t u g l D→
      FrameBoundOn K b u l B→
      ∀j≤l,∀x∈K,‖iteratedFDeriv ℝ j (g ∘ coefficientPhase t u) x‖≤C := by
  obtain ⟨C,c0,bd⟩:=phase_operator_tame (V:=V) (W:=W) ck b l l (by omega) T D B
  refine ⟨C*max 1 B,mul_nonneg c0 (zero_le_one.trans (le_max_left _ _)),fun t ht u g su sg out low j hj x hx=>?_⟩
  exact bd t ht u g su sg out low j hj x hx (max 1 B) (le_max_left _ _)
    (fun i hi a=>(low x hx i (hi.trans hj) a).trans (le_max_right _ _))

/-- The compact L² tame estimate for a single actual spatial derivative of the source. -/
theorem coefficient_phase_energy {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (sharp:k<2*(l+1)) (_:l≤k) (T D B:ℝ) (_:0≤D) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(u:X→V) (g:((ℝ×X)×V)→W),
      ContDiff ℝ k u→ContDiff ℝ k g→PhaseSymbolBound K t u g k D→
      FrameBoundOn K b u l B→∀E:ℝ,0≤E→
      FrameEnergyBoundOn K b u k E→
      ∀a:Fin k→Fin 3,(∫x in K,‖frameJet b (g ∘ coefficientPhase t u) x a‖^2 ∂μ)≤C*(1+E) := by
  obtain ⟨C,c0,op⟩:=phase_operator_tame (V:=V) (W:=W) ck b k l sharp T D B
  obtain ⟨L,L0,integrate⟩:=integrated_tame_jet (V:=V) ck b k C
  refine ⟨L,L0,fun t ht u g su sg out low E e0 high a=>?_⟩
  have sg':ContDiff ℝ k (g ∘ coefficientPhase t u):=sg.comp ((contDiff_const.prodMk contDiff_id).prodMk su)
  apply integrate u _ su (continuous_frameJet b sg' a).norm (fun _=>norm_nonneg _) _ E e0 high
  intro x hx H hp hi
  exact (norm_frame_le_operator b _ _).trans (op t ht u g su sg out low k le_rfl x hx H hp hi)

end SpatialPhase

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
