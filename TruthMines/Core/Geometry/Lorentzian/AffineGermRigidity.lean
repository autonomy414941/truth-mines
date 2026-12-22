module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-jet rigidity of maps preserving smooth affine connections

A map preserving two actual connection symbols satisfies a determined first-order
system for its value and derivative. Along a sufficiently small ball the derivative
bound forces any difference with zero initial value to vanish. This is the local
analytic argument for Sbierski, Lemma 3.1, when applied to equal-dimensional
Lorentzian isometries. No metric or isometry assumption is hidden in the analytic lemma.
-/
@[expose] public section
open Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace TruthMines.Core.Geometry.Lorentzian.AffineGerm
set_option autoImplicit false
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local differential inequality on a finite-dimensional chart. A
differentiable map that vanishes at one point and has derivative bounded by a
fixed multiple of its own norm vanishes on a whole open neighborhood. -/
theorem zero_germ_of_derivative_bound {h:E→F} {p:E} {K:ℝ} (hK:0≤K) (hp:h p=0)
    (bound:∀ᶠ x in 𝓝 p,DifferentiableAt ℝ h x ∧ ‖fderiv ℝ h x‖≤K*‖h x‖):
    h=ᶠ[𝓝 p] 0 :=by
  obtain ⟨r,hr,inc⟩:=Metric.mem_nhds_iff.mp bound
  let ρ:=min (r/2) (1/(2*(K+1)))
  have pos:0<ρ:=lt_min (by positivity) (by positivity)
  have kr:K*ρ<1:=by
    have s:ρ≤1/(2*(K+1)):=min_le_right _ _
    have hs:= (le_div_iff₀ (show 0<2*(K+1) by positivity)).mp s
    nlinarith
  let B:=closedBall p ρ
  have bp:p∈B:=mem_closedBall_self pos.le
  have inside {x:E} (hx:x∈B) : DifferentiableAt ℝ h x ∧ ‖fderiv ℝ h x‖≤K*‖h x‖:=
    inc ((mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (by linarith : r/2<r)))
  have hcont:ContinuousOn (fun x=>‖h x‖) B:=fun x hx=>(inside hx).1.continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,maxi⟩:=(isCompact_closedBall p ρ).exists_isMaxOn ⟨p,bp⟩ hcont
  have unif (x:E) (hx:x∈B) : ‖fderiv ℝ h x‖≤K*‖h z‖:=
    (inside hx).2.trans (mul_le_mul_of_nonneg_left (maxi hx) hK)
  have step:‖h z-h p‖≤(K*‖h z‖)*‖z-p‖:=
    (convex_closedBall p ρ).norm_image_sub_le_of_norm_fderiv_le (fun x hx=>(inside hx).1) unif bp hz
  rw [hp,sub_zero] at step
  have rz:‖z-p‖≤ρ:=by simpa only [dist_eq_norm] using (mem_closedBall.1 hz)
  have small:‖h z‖≤(K*ρ)*‖h z‖:=by
    calc
      _≤(K*‖h z‖)*ρ:=le_trans step (mul_le_mul_of_nonneg_left rz (mul_nonneg hK (norm_nonneg _)))
      _=_:=by ring
  have zero:‖h z‖=0:=by
    by_contra hn
    have hz':0<‖h z‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    exact (not_lt_of_ge small) (by simpa using mul_lt_mul_of_pos_right kr hz')
  filter_upwards [closedBall_mem_nhds p pos] with x hx
  have l:=maxi hx
  change ‖h x‖≤‖h z‖ at l
  rw [zero] at l
  exact norm_eq_zero.1 (le_antisymm l (norm_nonneg _))

/-- A completely determined first-order (Pfaffian) system with a smooth
right hand side has unique solution germs from one point. The application uses
the first jet of an isometry and the two actual Levi-Civita symbols. -/
theorem eq_germ_of_pfaffian_system {f g:E→F} {A:E×F→E→L[ℝ]F} {p:E}
    (hp:f p=g p) (sm:ContDiffAt ℝ 1 A (p,f p))
    (df:∀ᶠ x in 𝓝 p,HasFDerivAt f (A (x,f x)) x)
    (dg:∀ᶠ x in 𝓝 p,HasFDerivAt g (A (x,g x)) x):
    f=ᶠ[𝓝 p] g :=by
  obtain ⟨K,U,hU,lip⟩:=sm.exists_lipschitzOnWith
  have cf:ContinuousAt f p:=(Filter.Eventually.self_of_nhds df).continuousAt
  have cg:ContinuousAt g p:=(Filter.Eventually.self_of_nhds dg).continuousAt
  have ef:∀ᶠ x in 𝓝 p,(x,f x)∈U:=(continuousAt_id.prodMk cf).tendsto hU
  have eg:∀ᶠ x in 𝓝 p,(x,g x)∈U:=(continuousAt_id.prodMk cg).tendsto (hp ▸ hU)
  have bd:∀ᶠ x in 𝓝 p,DifferentiableAt ℝ (fun x=> f x-g x) x ∧
      ‖fderiv ℝ (fun x=>f x-g x) x‖≤(K:ℝ)*‖f x-g x‖:=by
    filter_upwards [df,dg,ef,eg] with x hf hg hx hy
    refine ⟨(hf.sub hg).differentiableAt,?_⟩
    change ‖fderiv ℝ (f-g) x‖≤_
    rw [(hf.sub hg).fderiv]
    have s:=lip.dist_le_mul (x:=(x,f x)) (y:=(x,g x)) hx hy
    simpa [Prod.dist_eq,dist_eq_norm] using s
  have h:=zero_germ_of_derivative_bound (h:=fun x=>f x-g x) (p:=p) K.coe_nonneg (sub_eq_zero.2 hp) bd
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

/-- The first jet of an affine map is a solution of a determined first-order
system. Both coefficient arguments are the actual connection symbols in local
trivializations; no geodesic flow or exponential map is assumed. -/
def affineJetField (S:E→E→L[ℝ]E→L[ℝ]E) (T:F→F→L[ℝ]F→L[ℝ]F)
    (z:E×(F×(E→L[ℝ]F))) : E→L[ℝ](F×(E→L[ℝ]F)) :=
  let L:=z.2.2
  L.prod (((ContinuousLinearMap.compL ℝ E E F L).comp (S z.1)) -
    (((ContinuousLinearMap.compL ℝ E F F).flip L).comp ((T z.2.1).comp L)))

omit [FiniteDimensional ℝ E] in
theorem affineJetField_apply (S:E→E→L[ℝ]E→L[ℝ]E) (T:F→F→L[ℝ]F→L[ℝ]F)
    (x:E) (y:F) (L:E→L[ℝ]F) (v w:E) :
    (affineJetField S T (x,y,L) v).2 w=L (S x v w)-T y (L v) (L w):=rfl

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
private theorem smoothJetField {S:E→E→L[ℝ]E→L[ℝ]E} {T:F→F→L[ℝ]F→L[ℝ]F}
    {x:E} {y:F} {L:E→L[ℝ]F} (s:ContDiffAt ℝ 1 S x) (t:ContDiffAt ℝ 1 T y) :
    ContDiffAt ℝ 1 (affineJetField S T) (x,y,L) := by
  let U:=E×(F×(E→L[ℝ]F))
  have sx:ContDiffAt ℝ 1 (fun z:U=>S z.1) (x,y,L):=s.comp _ contDiffAt_fst
  have ty:ContDiffAt ℝ 1 (fun z:U=>T z.2.1) (x,y,L):=t.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)
  have ll:ContDiff ℝ 1 (fun z:U=>z.2.2):=by fun_prop
  let C : (E→L[ℝ]F)→L[ℝ](E→L[ℝ]E)→L[ℝ](E→L[ℝ]F) := ContinuousLinearMap.compL ℝ E E F
  let D : (E→L[ℝ]F)→L[ℝ](F→L[ℝ]F)→L[ℝ](E→L[ℝ]F) := (ContinuousLinearMap.compL ℝ E F F).flip
  have sc:ContDiffAt ℝ 1 (fun z:U=>C z.2.2) (x,y,L):=
    (show ContDiff ℝ 1 C from ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E→L[ℝ]F) (F:=(E→L[ℝ]E)→L[ℝ](E→L[ℝ]F)) C).contDiffAt.fun_comp _ ll.contDiffAt
  have sd:ContDiffAt ℝ 1 (fun z:U=>D z.2.2) (x,y,L):=
    (show ContDiff ℝ 1 D from ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E→L[ℝ]F) (F:=(F→L[ℝ]F)→L[ℝ](E→L[ℝ]F)) D).contDiffAt.fun_comp _ ll.contDiffAt
  have a:=sc.clm_comp sx
  have b:=sd.clm_comp (ty.clm_comp ll.contDiffAt)
  let P : ((E→L[ℝ]F)×(E→L[ℝ]E→L[ℝ]F)) ≃ₗᵢ[ℝ] (E→L[ℝ](F×(E→L[ℝ]F))) := ContinuousLinearMap.prodₗᵢ ℝ
  have sp:ContDiff ℝ 1 (fun q:((E→L[ℝ]F)×(E→L[ℝ]E→L[ℝ]F))=>q.1.prod q.2):=by
    change ContDiff ℝ 1 (P.toContinuousLinearEquiv:((E→L[ℝ]F)×(E→L[ℝ]E→L[ℝ]F))→E→L[ℝ](F×(E→L[ℝ]F)))
    exact ContinuousLinearEquiv.contDiff (𝕜:=ℝ) (E:=(E→L[ℝ]F)×(E→L[ℝ]E→L[ℝ]F)) (F:=E→L[ℝ](F×(E→L[ℝ]F))) P.toContinuousLinearEquiv
  exact sp.contDiffAt.fun_comp _ (ll.contDiffAt.prodMk (a.sub b))

/-- In smooth affine charts, an affine map is locally determined by its value
and differential at one point. The hypothesis is the coordinate expression
of preservation of the two affine connections, not a uniqueness assumption. -/
theorem affine_maps_agree_of_first_jet {S:E→E→L[ℝ]E→L[ℝ]E} {T:F→F→L[ℝ]F→L[ℝ]F}
    {f g:E→F} {p:E} (s:ContDiffAt ℝ 1 S p) (t:ContDiffAt ℝ 1 T (f p))
    (hp:f p=g p) (hd:fderiv ℝ f p=fderiv ℝ g p)
    (af:∀ᶠ x in 𝓝 p,ContDiffAt ℝ 2 f x ∧ ∀v w:E,
      fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ f x (S x v w) -
        T (f x) (fderiv ℝ f x v) (fderiv ℝ f x w))
    (ag:∀ᶠ x in 𝓝 p,ContDiffAt ℝ 2 g x ∧ ∀v w:E,
      fderiv ℝ (fderiv ℝ g) x v w = fderiv ℝ g x (S x v w) -
        T (g x) (fderiv ℝ g x v) (fderiv ℝ g x w)) :
    (fun x=>(f x,fderiv ℝ f x))=ᶠ[𝓝 p] (fun x=>(g x,fderiv ℝ g x)) := by
  have law (u:E→F) (x:E) (h:ContDiffAt ℝ 2 u x)
      (q:∀v w:E,fderiv ℝ (fderiv ℝ u) x v w=fderiv ℝ u x (S x v w)-T (u x) (fderiv ℝ u x v) (fderiv ℝ u x w)):
      HasFDerivAt (fun y=>(u y,fderiv ℝ u y)) (affineJetField S T (x,u x,fderiv ℝ u x)) x := by
    have d:HasFDerivAt u (fderiv ℝ u x) x:=(h.differentiableAt (by norm_num)).hasFDerivAt
    have dd:HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x:=
      ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have eq: (fderiv ℝ u x).prod (fderiv ℝ (fderiv ℝ u) x) = affineJetField S T (x,u x,fderiv ℝ u x) := by
      apply ContinuousLinearMap.ext
      intro v
      apply Prod.ext
      · rfl
      · exact ContinuousLinearMap.ext fun w=>q v w
    rw [←eq]
    exact d.prodMk dd
  exact eq_germ_of_pfaffian_system (Prod.ext hp hd) (smoothJetField s t)
    (af.mono fun x hx=>law f x hx.1 hx.2) (ag.mono fun x hx=>law g x hx.1 hx.2)
end TruthMines.Core.Geometry.Lorentzian.AffineGerm
