module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SobolevProducts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Comp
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

section Localization
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite-dimensional spacetime/state coefficient on an arbitrary open chart has a
smooth global extension which is exactly the original coefficient near the datum and a
specified constant off a compact set in that chart. Every homogeneous linear constraint
holds globally if it holds on the chart and on the background. All perturbation jet
bounds follow from the construction, not from auxiliary assumptions on the caller. -/
theorem localize_constrained_coefficient {U:Set E} (openU:IsOpen U) {x:E} (hx:x∈U)
    {f:E→F} (sf:ContDiffOn ℝ ∞ f U) (L:Submodule ℝ F) (b:F) (hb:b∈L)
    (hf:∀y∈U,f y∈L) :
    ∃ (O K:Set E) (g:E→F),IsOpen O ∧ x∈O ∧ O⊆U ∧ IsCompact K ∧ K⊆U ∧
      ContDiff ℝ ∞ g ∧ EqOn g f O ∧ (∀y∉K,g y=b) ∧ (∀y,g y∈L) ∧
      ∀ r:ℕ,∃M:ℝ,∀y,‖iteratedFDeriv ℝ r (fun z=>g z-b) y‖≤M := by
  obtain ⟨a,sub,comp,da,_,ax⟩:=exists_contDiff_tsupport_subset (n:=⊤) (openU.mem_nhds hx)
  let χ:=fun y=>Real.smoothTransition (2*a y)
  have dχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul da)
  let K:=tsupport a
  let O:=U∩{y|1/2<a y}
  let g:=fun z=>b+χ z • (f z-b)
  have hO : IsOpen O := openU.inter (isOpen_lt continuous_const da.continuous)
  have near (y:E) (hy:y∈O) : g y=f y := by
    have hχ : χ y=1:=Real.smoothTransition.one_of_one_le (by have h:(1:ℝ)/2<a y:=hy.2; linarith)
    simp only [g,hχ,one_smul]
    abel
  have zero (y:E) (hy:y∉K) : g =ᶠ[𝓝 y] fun _=>b := by
    have h0 : a =ᶠ[𝓝 y] fun _=>0 := notMem_tsupport_iff_eventuallyEq.mp hy
    filter_upwards [h0] with z hz
    have hχ : χ z=0:=Real.smoothTransition.zero_of_nonpos (by rw [hz];norm_num)
    simp only [g,hχ,zero_smul,add_zero]
  have dg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.2
    intro y
    by_cases hy:y∈K
    · exact contDiffAt_const.add (dχ.contDiffAt.smul ((sf.contDiffAt (openU.mem_nhds (sub hy))).sub contDiffAt_const))
    · exact contDiffAt_const.congr_of_eventuallyEq (zero y hy)
  have range (y:E) : g y∈L := by
    by_cases h:y∈K
    · exact L.add_mem hb (L.smul_mem _ (L.sub_mem (hf _ (sub h)) hb))
    · rw [(zero y h).self_of_nhds]; exact hb
  have supp : HasCompactSupport (fun z=>g z-b) := by
    apply comp.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport a)
    intro y hy
    by_contra hn
    exact hy (by change g y-b=0; rw [(zero y hn).self_of_nhds,sub_self])
  refine ⟨O,K,g,hO,⟨hx,by change (1:ℝ)/2<a x;rw [ax];norm_num⟩,inter_subset_left,comp,sub,
    dg,near,fun y hy=>(zero y hy).self_of_nhds,range,?_⟩
  intro r
  exact (supp.iteratedFDeriv (𝕜:=ℝ) r).exists_bound_of_continuous
    ((dg.sub contDiff_const).continuous_iteratedFDeriv (by exact_mod_cast le_top))

end Localization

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

/-- In the genuine higher chain rule, when two high blocks cannot occur, the dependence
on the high physical ordered derivatives is linear. All constants involve only the lower
jet of the inner field and the coefficient derivatives at its actual value. -/
theorem tame_frame_composition {n k l:ℕ} (sharp:k<2*(l+1)) {f:E→F} {g:F→G} {x:E}
    (frame:Fin n→E) (rg:ContDiffAt ℝ k g (f x)) (rf:ContDiffAt ℝ k f x)
    (C B:ℝ) (c0:0≤C) (b1:1≤B) (outer:∀j≤k,‖iteratedFDeriv ℝ j g (f x)‖≤C)
    (low:∀j≤l,∀v:Fin j→Fin n,‖frameJet frame f x v‖≤B) (v:Fin k→Fin n) :
    ‖frameJet frame (g ∘ f) x v‖ ≤
      (Fintype.card (OrderedFinpartition k):ℝ)*C*B^k*
        (1+∑ α:FrameIndex n k,‖frameJet frame f x α.2‖) := by
  classical
  let a:=fun α:FrameIndex n k=>‖frameJet frame f x α.2‖
  let H:=1+∑α,a α
  have a0 (i:FrameIndex n k):0≤a i:=norm_nonneg _
  have h1 : 1≤H := by dsimp only [H]; linarith [sum_nonneg (s:=univ) (fun i _=>a0 i)]
  have high (j:ℕ) (hj:j≤k) (v:Fin j→Fin n) : ‖frameJet frame f x v‖≤H := by
    let α:FrameIndex n k:=⟨⟨j,Nat.lt_succ_of_le hj⟩,v⟩
    have z:=single_le_sum (s:=univ) (f:=a) (fun i _=>a0 i) (mem_univ α)
    change a α≤1+∑i,a i
    linarith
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
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,H,a,frameJet] using z

private theorem one_add_sum_sq {ι:Type*} [Fintype ι] (a:ι→ℝ) :
    (1+∑i,a i)^2≤2*(1+(Fintype.card ι:ℝ)*∑i,a i^2) := by
  have c : (∑i,a i)^2≤(Fintype.card ι:ℝ)*∑i,a i^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a))
  nlinarith [sq_nonneg ((∑i,a i)-1)]

private theorem continuous_frameJet {n j:ℕ} (frame:Fin n→E) {f:E→F} (sf:ContDiff ℝ ∞ f)
    (α:Fin j→Fin n) : Continuous (fun x=>frameJet frame f x α) := by
  have c : Continuous (iteratedFDeriv ℝ j f) := sf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  unfold frameJet
  fun_prop

/-- The physical L² tame estimate on a compact spatial set. Only lower ordered
jets occur in the coefficient B; the top-order physical energies on the right
have power one and can therefore be propagated on a common time slab. -/
theorem tame_frame_spatial_energy [MeasurableSpace E] [BorelSpace E]
    (μ:Measure E) [IsFiniteMeasureOnCompacts μ] {K:Set E} (compact:IsCompact K)
    {n k l:ℕ} (sharp:k<2*(l+1)) {f:E→F} {g:F→G} (frame:Fin n→E)
    (rg:ContDiff ℝ ∞ g) (rf:ContDiff ℝ ∞ f) (C B:ℝ) (c0:0≤C) (b1:1≤B)
    (outer:∀x∈K,∀j≤k,‖iteratedFDeriv ℝ j g (f x)‖≤C)
    (low:∀x∈K,∀j≤l,∀v:Fin j→Fin n,‖frameJet frame f x v‖≤B) (v:Fin k→Fin n) :
    (∫x in K,‖frameJet frame (g ∘ f) x v‖^2 ∂μ) ≤
      ((Fintype.card (OrderedFinpartition k):ℝ)*C*B^k)^2*2*
      (μ.real K+(Fintype.card (FrameIndex n k):ℝ)*
        ∑α:FrameIndex n k,∫x in K,‖frameJet frame f x α.2‖^2 ∂μ) := by
  classical
  let D:=(Fintype.card (OrderedFinpartition k):ℝ)*C*B^k
  let a:=fun (x:E) (α:FrameIndex n k)=>‖frameJet frame f x α.2‖
  let N:ℝ:=Fintype.card (FrameIndex n k)
  have d0:0≤D:=by dsimp only [D]; positivity
  have ca (α:FrameIndex n k) : Continuous (fun x=>(a x α)^2) := (continuous_frameJet frame rf α.2).norm.pow 2
  have cie (α:FrameIndex n k) : IntegrableOn (fun x=>(a x α)^2) K μ := (ca α).continuousOn.integrableOn_compact compact
  have cs : Continuous (fun x=>∑α,(a x α)^2) := continuous_finsetSum _ (fun i _=>ca i)
  have si : IntegrableOn (fun x=>∑α,(a x α)^2) K μ := cs.continuousOn.integrableOn_compact compact
  have ci : IntegrableOn (fun _:E=>(1:ℝ)) K μ := continuousOn_const.integrableOn_compact compact
  have left : IntegrableOn (fun x=>‖frameJet frame (g ∘ f) x v‖^2) K μ :=
    ((continuous_frameJet frame (rg.comp rf) v).norm.pow 2).continuousOn.integrableOn_compact compact
  have right : IntegrableOn (fun x=> D^2*2*(1+N*∑α,(a x α)^2)) K μ :=
    (ci.add (si.const_mul N)).const_mul (D^2*2)
  have pt (x:E) (hx:x∈K) : ‖frameJet frame (g ∘ f) x v‖^2≤D^2*2*(1+N*∑α,(a x α)^2) := by
    have base:=tame_frame_composition sharp frame (rg.contDiffAt.of_le (by exact_mod_cast le_top))
      (rf.contDiffAt.of_le (by exact_mod_cast le_top)) C B c0 b1 (outer x hx) (low x hx) v
    change ‖frameJet frame (g ∘ f) x v‖≤D*(1+∑α,a x α) at base
    have p:=one_add_sum_sq (a x)
    calc
      ‖frameJet frame (g ∘ f) x v‖^2 ≤ (D*(1+∑α,a x α))^2 := by gcongr
      _ = D^2*(1+∑α,a x α)^2 := mul_pow _ _ _
      _ ≤ D^2*(2*(1+N*∑α,(a x α)^2)) := mul_le_mul_of_nonneg_left p (sq_nonneg D)
      _ = _ := by ring
  calc
    _ ≤ ∫x in K,D^2*2*(1+N*∑α,(a x α)^2) ∂μ := setIntegral_mono_on left right compact.measurableSet pt
    _ = D^2*2*(μ.real K+N*∑α:FrameIndex n k,∫x in K,(a x α)^2 ∂μ) := by
      rw [integral_const_mul,integral_add ci (si.const_mul N),setIntegral_const,smul_eq_mul,mul_one,
        integral_const_mul,integral_finsetSum _ (fun i _=>cie i)]


open TemperedDistribution
open scoped BesselPotentialSpace SchwartzMap InnerProductSpace
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)

private theorem testL2Sq (φ:𝓢(X,ℂ)) :
    ‖φ.toLp 2 μ‖^2=∫x,‖φ x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq (φ.toLp 2 μ),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 μ] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

private theorem sqrt_le_full_sum {k:ℕ} (W:ℕ→ℝ) (j:ℕ) (hj:j≤k) :
    Real.sqrt (W j)≤∑t:Fin (k+1),Real.sqrt (W t.val) := by
  let i:Fin (k+1):=⟨j,Nat.lt_succ_of_le hj⟩
  change Real.sqrt (W i.val)≤∑t:Fin (k+1),Real.sqrt (W t.val)
  exact Finset.single_le_sum (s:=Finset.univ) (f:=fun t:Fin (k+1)=>Real.sqrt (W t.val))
    (fun t _=>Real.sqrt_nonneg (W t.val)) (Finset.mem_univ i)


set_option maxHeartbeats 650000 in
/-- Localized coefficient substitution on the actual integer Bessel scale. A common
compact region, bounds on the outer coefficient and a lower jet bound give one
constant for all smooth inputs. Their high spatial energies enter only linearly in
the native norm of the result. The returned element represents the actual composite. -/
theorem native_localized_coefficient_estimate (b:OrthonormalBasis (Fin 3) ℝ X)
    {K:Set X} (compact:IsCompact K) {k l:ℕ} (sharp:k<2*(l+1))
    {C B:ℝ} (c0:0≤C) (b1:1≤B) :
    ∃D:ℝ,0≤D ∧ ∀ (f:X→F) (g:F→ℂ),ContDiff ℝ ∞ f→ContDiff ℝ ∞ g→
      tsupport (g ∘ f)⊆K→(∀x∈K,∀j≤k,‖iteratedFDeriv ℝ j g (f x)‖≤C)→
      (∀x∈K,∀j≤l,∀v:Fin j→Fin 3,‖frameJet b f x v‖≤B)→
      ∀ M:ℝ,0≤M→(∀j≤k,∀v:Fin j→Fin 3,(∫x in K,‖frameJet b f x v‖^2 ∂μ)≤M^2)→
      ∃ (u:H^{(k:ℝ)}(X)) (φ:𝓢(X,ℂ)),(∀x,φ x=g (f x)) ∧ u.toDistr=φ ∧ ‖u‖≤D*(1+M) := by
  classical
  obtain ⟨J,_,represent,⟨A,a0,jetNorm⟩,_,_⟩:=Sobolev.native_schwartz_frame_estimates b k
  let d (j:ℕ):ℝ:=(Fintype.card (OrderedFinpartition j):ℝ)*C*B^j
  let n (j:ℕ):ℝ:=Fintype.card (FrameIndex 3 j)
  let w (j:ℕ):ℝ:=(d j)^2*2*((μ).real K+(n j)^2)
  let S:=∑i:Fin (k+1),Real.sqrt (w i.val)
  have vol : 0≤(μ).real K := ENNReal.toReal_nonneg
  have w0 (j:ℕ):0≤w j:=by dsimp [w]; positivity
  have s0 : 0≤S:=sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  refine ⟨A*S,mul_nonneg a0 s0,fun f g sf sg support outer low M m0 energy=>?_⟩
  have compactComp:HasCompactSupport (g ∘ f):=compact.of_isClosed_subset (isClosed_tsupport _) support
  let φ:=compactComp.toSchwartzMap (sg.comp sf)
  refine ⟨J φ,φ,fun _=>rfl,represent φ,?_⟩
  have p0 : 0≤1+M:=by linarith
  have mul1 : 1≤(1+M)^2 := by nlinarith [sq_nonneg M]
  have mulM : M^2≤(1+M)^2 := by nlinarith
  have bound (j:ℕ) (hj:j≤k) (v:Fin j→Fin 3) :
      ‖(Sobolev.frameTestDerivative b v φ).toLp 2 μ‖≤S*(1+M) := by
    have nj : 0≤n j:=Nat.cast_nonneg _
    have sumE : (∑α:FrameIndex 3 j,∫x in K,‖frameJet b f x α.2‖^2 ∂μ)≤n j*M^2 := by
      have z:=sum_le_sum (s:=(univ:Finset (FrameIndex 3 j)))
        (fun α _=>energy α.1.val ((Nat.lt_succ_iff.1 α.1.isLt).trans hj) α.2)
      simpa only [sum_const,card_univ,nsmul_eq_mul,n] using z
    have major: (μ).real K+n j*(∑α:FrameIndex 3 j,∫x in K,‖frameJet b f x α.2‖^2 ∂μ)≤
        ((μ).real K+(n j)^2)*(1+M)^2 := by
      calc
        _ ≤ (μ).real K+n j*(n j*M^2):=add_le_add_right (mul_le_mul_of_nonneg_left sumE nj) _
        _ = (μ).real K+(n j)^2*M^2:=by ring
        _ ≤ (μ).real K*(1+M)^2+(n j)^2*(1+M)^2:=
          add_le_add (le_mul_of_one_le_right vol mul1) (mul_le_mul_of_nonneg_left mulM (sq_nonneg _))
        _ = _:=by ring
    have e:=tame_frame_spatial_energy μ compact (by omega : j<2*(l+1)) b sg sf C B c0 b1
      (fun x h t ht=>outer x h t (ht.trans hj)) low v
    have repr (x:X) : Sobolev.frameTestDerivative b v φ x=frameJet b (g ∘ f) x v :=
      Sobolev.frameTestDerivative_apply b v φ x
    have outside (x:X) (hx:x∉K) : ‖frameJet b (g ∘ f) x v‖^2=0 := by
      have nh:x∉tsupport (g ∘ f):=fun mt=>hx (support mt)
      have z:iteratedFDeriv ℝ j (g ∘ f) x=0 := by
        by_contra h
        exact nh (support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=g ∘ f) j h)
      simp [frameJet,z]
    have vSq : ‖(Sobolev.frameTestDerivative b v φ).toLp 2 μ‖^2 ≤ w j*(1+M)^2 := by
      rw [testL2Sq];simp_rw [repr]
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero outside]
      apply e.trans
      change (d j)^2*2*_≤_
      exact (mul_le_mul_of_nonneg_left major (show 0≤(d j)^2*2 by positivity)).trans_eq (mul_assoc ((d j)^2*2) ((μ).real K+(n j)^2) ((1+M)^2)).symm
    have vN : ‖(Sobolev.frameTestDerivative b v φ).toLp 2 μ‖≤Real.sqrt (w j)*(1+M) := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) p0)).mp
      rwa [mul_pow,Real.sq_sqrt (w0 j)]
    exact vN.trans (mul_le_mul_of_nonneg_right (sqrt_le_full_sum w j hj) p0)
  exact (jetNorm φ _ (mul_nonneg s0 p0) bound).trans_eq (mul_assoc A S (1+M)).symm


end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
