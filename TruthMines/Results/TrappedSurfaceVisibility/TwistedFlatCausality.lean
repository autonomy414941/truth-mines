module

public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatMetric
import all TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatAtlas
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.ProjIcc

/-!
# Native causality of the flat glide quotient

Lift each genuine smooth causal curve piece using the covering-space path
lifting theorem, and compare its endpoint displacement using Minkowski
speed. Conversely, a straight line joining any causally related lifts
descends to a native causal piece. Compact diamonds and strong causality
then follow directly from the quotient covering and the fact that the
deck action leaves the Cartesian time coordinate unchanged.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "coverProj" => TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat.π
local notation "axis" => (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 4))

/-- Cartesian projection to the three spatial coordinates. -/
def spatial : V₄ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 => axis i.succ)

theorem spatial_eval (v : V₄) (i : Fin 3) : spatial v i = v i.succ := rfl

theorem spatial_normSq (v : V₄) : ‖spatial v‖^2 = ∑ i : Fin 3, (v i.succ)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [spatial_eval,Real.norm_eq_abs]

theorem pair_self (v : V₄) : flatPair v v = -(v 0)^2+‖spatial v‖^2 := by
  rw [flatPair_eval,spatial_normSq]
  simp only [pow_two]

/-- The covering Minkowski future order, expressed by its exact spatial norm. -/
def coverOrder (x y : V₄) : Prop :=
  ‖spatial (y-x)‖ ≤ y 0-x 0

theorem coverOrder_refl (x : V₄) : coverOrder x x := by
  simp [coverOrder]

theorem coverOrder_trans {x y z : V₄} (hxy : coverOrder x y) (hyz : coverOrder y z) :
    coverOrder x z := by
  unfold coverOrder at *
  calc
    ‖spatial (z-x)‖ = ‖spatial (z-y)+spatial (y-x)‖ := by rw [← map_add]; congr 1; abel
    _ ≤ ‖spatial (z-y)‖+‖spatial (y-x)‖ := norm_add_le _ _
    _ ≤ z 0-x 0 := by linarith

theorem coverOrder_time {x y : V₄} (h : coverOrder x y) : x 0 ≤ y 0 := by
  unfold coverOrder at h
  linarith [norm_nonneg (spatial (y-x))]

theorem coverOrder_norm {x y : V₄} (h : coverOrder x y) :
    ‖y-x‖ ≤ 2*(y 0-x 0) := by
  have ht := coverOrder_time h
  have hs : ‖spatial (y-x)‖^2 ≤ (y 0-x 0)^2 := by
    unfold coverOrder at h
    nlinarith [norm_nonneg (spatial (y-x))]
  have he : ‖y-x‖^2 = (y 0-x 0)^2+‖spatial (y-x)‖^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_succ,spatial_normSq]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (y-x)]

theorem pi_time_eq {x y : V₄} (h : coverProj x = coverProj y) : x 0=y 0 := by
  obtain ⟨g,e⟩ := π_eq_iff.mp h
  rw [← e,act_t]

/-- Well-defined Cartesian time on the quotient. -/
def time (p : Spacetime) : ℝ :=
  Quotient.lift (fun x : V₄ => x 0)
    (fun _ _ h => pi_time_eq (Quotient.sound h)) p

@[simp] theorem time_proj (p : V₄) : time (coverProj p) = p 0 := rfl

theorem time_continuous : Continuous time :=
  π_covering.toIsQuotientMap.continuous_iff.2 (axis 0).continuous

private theorem lift_smoothAt {γ : ℝ → Spacetime} {L : ℝ → V₄} (hL : Continuous L)
    {s : ℝ} (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ γ s)
    (hp : (coverProj ∘ L) =ᶠ[𝓝 s] γ) :
    ContDiffAt ℝ ∞ L s := by
  let e := chartAt V₄ (γ s)
  have hsm : ContDiffAt ℝ ∞ (e ∘ γ) s :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (γ s))
        (mem_chart_source V₄ (γ s))).comp s hg)
  have eSrc : ∀ᶠ t in 𝓝 s, γ t ∈ e.source :=
    hg.continuousAt.eventually (e.open_source.mem_nhds (mem_chart_source V₄ (γ s)))
  have hsEq : coverProj (L s) = coverProj ((e ∘ γ) s) := by
    have h := hp.eq_of_nhds
    change coverProj (L s) = coverProj (e (γ s))
    rw [← congrFun (chart_inverse (γ s)) (e (γ s)),e.left_inv (mem_chart_source V₄ (γ s))]
    exact h
  obtain ⟨g,hg⟩ := π_eq_iff.mp hsEq
  let H := π_covering.isCoveringMap.isLocalHomeomorph
  let U := H.localInverseAt (L s)
  have h₁ : ∀ᶠ t in 𝓝 s, L t ∈ U.target :=
    hL.continuousAt.eventually (U.open_target.mem_nhds H.self_mem_localInverseAt_target)
  have h₂ : ∀ᶠ t in 𝓝 s, act g ((e ∘ γ) t) ∈ U.target := by
    apply ((contDiff_act g).continuous.continuousAt.comp hsm.continuousAt).eventually
    change U.target ∈ 𝓝 (act g ((e ∘ γ) s))
    rw [hg]
    exact U.open_target.mem_nhds H.self_mem_localInverseAt_target
  have he : L =ᶠ[𝓝 s] fun t => act g ((e ∘ γ) t) := by
    filter_upwards [hp,eSrc,h₁,h₂] with t ht hs hL hA
    apply H.injOn_localInverseAt_target hL hA
    rw [π_act]
    change coverProj (L t) = coverProj (e (γ t))
    rw [← congrFun (chart_inverse (γ s)) (e (γ t)),e.left_inv hs]
    exact ht
  exact ((contDiff_act g).contDiffAt.comp s hsm).congr_of_eventuallyEq he

private theorem lift_velocity {γ : ℝ → Spacetime} {L : ℝ → V₄} {s : ℝ}
    (hL : ContDiffAt ℝ ∞ L s) (he : (coverProj ∘ L) =ᶠ[𝓝 s] γ) :
    ∃ g : Deck, curveVelocity (I := I₄) γ s = deckLinear g (deriv L s) := by
  obtain ⟨g,hg⟩ := projection_mfderiv (L s)
  refine ⟨g,?_⟩
  have hc : (curveVelocity (I := I₄) γ s : V₄) =
      (curveVelocity (I := I₄) (coverProj ∘ L) s : V₄) := by
    unfold curveVelocity
    rw [he.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I₄)]
    simp [tangentSpaceCast]
  rw [hc]
  unfold curveVelocity
  have hcomp := mfderiv_comp s (projection_smooth.mdifferentiableAt (by simp))
    (hL.contMDiffAt.mdifferentiableAt (by simp))
  have hd : (mfderiv 𝓘(ℝ,ℝ) I₄ L s (1:ℝ) : V₄) = deriv L s := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hcomp]
  change mfderiv I₄ I₄ coverProj (L s) (mfderiv 𝓘(ℝ,ℝ) I₄ L s (1:ℝ)) = _
  rw [hg]
  exact congrArg (deckLinear g) hd

private theorem strict_scalar {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (d : ℝ → ℝ)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (d s) s)
    (hp : ∀ s ∈ Ioo a b, 0 < d s) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hd s hs).deriv]
    exact hp s hs
  · exact ⟨le_rfl,hab.le⟩
  · exact ⟨hab.le,le_rfl⟩
  · exact hab

private theorem weak_scalar {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (d : ℝ → ℝ)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (d s) s)
    (hp : ∀ s ∈ Ioo a b, 0 ≤ d s) : f a ≤ f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
  · intro s hs
    rw [interior_Icc] at hs
    exact (hd s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hd s hs).deriv]
    exact hp s hs
  · exact ⟨le_rfl,hab.le⟩
  · exact ⟨hab.le,le_rfl⟩
  · exact hab.le

private theorem lift_piece {p q : Spacetime} (c : SmoothCurvePiece I₄ p q)
    (hc : c.IsFutureCausal orientation) {x : V₄} (hx : coverProj x = p) :
    ∃ y : V₄, coverProj y = q ∧ coverOrder x y ∧
      (c.IsFutureTimelike orientation → |y 1-x 1| < y 0-x 0) := by
  let J := Icc c.start c.finish
  let clamp := projIcc c.start c.finish c.ordered.le
  have ccont : ContinuousOn c.curve J := fun t ht =>
    (c.smooth t ht).continuousAt.continuousWithinAt
  let f : C(ℝ,Spacetime) := ⟨fun s => c.curve (clamp s),
    ccont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => (clamp t).2)⟩
  have hstart : coverProj x = f c.start := by
    change coverProj x = c.curve (clamp c.start)
    rw [show (clamp c.start : ℝ) = c.start by simp [clamp]]
    exact hx.trans c.start_eq.symm
  obtain ⟨L,⟨hL0,hproj⟩,_⟩ := π_covering.isCoveringMap.existsUnique_continuousMap_lifts
    f c.start x hstart
  have hEq (s : ℝ) (hs : s ∈ J) : coverProj (L s) = c.curve s := by
    have e := congrFun hproj s
    change coverProj (L s) = c.curve (clamp s) at e
    rw [show (clamp s : ℝ) = s from congrArg Subtype.val (projIcc_of_mem c.ordered.le hs)] at e
    exact e
  have hsmooth (s : ℝ) (hs : s ∈ Ioo c.start c.finish) : ContDiffAt ℝ ∞ L s := by
    apply lift_smoothAt L.continuous (c.smooth s ⟨hs.1.le,hs.2.le⟩)
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact hEq t ⟨ht.1.le,ht.2.le⟩
  have hvel (s : ℝ) (hs : s ∈ Ioo c.start c.finish) :
      ∃ g : Deck, curveVelocity (I := I₄) c.curve s = deckLinear g (deriv L s) := by
    apply lift_velocity (hsmooth s hs)
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact hEq t ⟨ht.1.le,ht.2.le⟩
  have hv (s : ℝ) (hs : s ∈ Ioo c.start c.finish) :
      flatPair (deriv L s) (deriv L s) ≤ 0 ∧ 0 ≤ deriv L s 0 := by
    obtain ⟨g,hg⟩ := hvel s hs
    have h := (futureCausal_iff (c.curve s) _).1 (hc s ⟨hs.1.le,hs.2.le⟩).1
    rw [hg,deck_preserves_pair,deckLinear_eval] at h
    exact ⟨h.1,by simpa using h.2⟩
  have ht (s : ℝ) (hs : s ∈ Ioo c.start c.finish) :
      HasDerivAt (fun t => L t 0) (deriv L s 0) s :=
    (axis 0).hasFDerivAt.comp_hasDerivAt s ((hsmooth s hs).differentiableAt (by simp)).hasDerivAt
  have dtmono := weak_scalar c.ordered ((axis 0).continuous.comp L.continuous).continuousOn
    _ ht (fun s hs => (hv s hs).2)
  change L c.start 0 ≤ L c.finish 0 at dtmono
  refine ⟨L c.finish,(hEq _ ⟨c.ordered.le,le_rfl⟩).trans c.finish_eq,?_,?_⟩
  · let z := spatial (L c.finish-L c.start)
    let φ : V₄ →L[ℝ] ℝ := (innerSL ℝ z).comp spatial
    have speed (s : ℝ) (hs : s ∈ Ioo c.start c.finish) :
        φ (deriv L s) ≤ ‖z‖ * deriv L s 0 := by
      have h := hv s hs
      rw [pair_self] at h
      have hnorm : ‖spatial (deriv L s)‖ ≤ deriv L s 0 := by
        nlinarith [norm_nonneg (spatial (deriv L s))]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg z))
    have hd (s : ℝ) (hs : s ∈ Ioo c.start c.finish) :
        HasDerivAt (fun t => ‖z‖ * L t 0 - φ (L t))
          (‖z‖ * deriv L s 0-φ (deriv L s)) s :=
      ((ht s hs).const_mul _).sub
        (φ.hasFDerivAt.comp_hasDerivAt s ((hsmooth s hs).differentiableAt (by simp)).hasDerivAt)
    have hmon := weak_scalar c.ordered
      ((continuous_const.mul ((axis 0).continuous.comp L.continuous)).sub
        (φ.continuous.comp L.continuous)).continuousOn _ hd
      (fun s hs => sub_nonneg.mpr (speed s hs))
    change ‖z‖ * L c.start 0 - φ (L c.start) ≤ ‖z‖ * L c.finish 0 - φ (L c.finish) at hmon
    have hφ : φ (L c.finish)-φ (L c.start) = ‖z‖^2 := by
      rw [← map_sub]
      change inner ℝ z z = ‖z‖^2
      exact real_inner_self_eq_norm_sq _
    unfold coverOrder
    rw [← hL0]
    change ‖z‖ ≤ L c.finish 0-L c.start 0
    by_cases hz : z = 0
    · simp [hz]
      exact dtmono
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hm : ‖z‖ * ‖z‖ ≤ ‖z‖ * (L c.finish 0-L c.start 0) := by nlinarith [hmon,hφ]
      exact le_of_mul_le_mul_left hm hpos
  · intro htim
    have hstrict (s : ℝ) (hs : s ∈ Ioo c.start c.finish) : |deriv L s 1| < deriv L s 0 := by
      obtain ⟨g,hg⟩ := hvel s hs
      have h := (htim.2 s ⟨hs.1.le,hs.2.le⟩).1
      change flatPair (curveVelocity (I := I₄) c.curve s) _ < 0 at h
      rw [hg,deck_preserves_pair,flatPair_eval] at h
      have hsq := Finset.single_le_sum (f := fun i : Fin 3 =>
        deriv L s i.succ * deriv L s i.succ) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ 0)
      change deriv L s 1 * deriv L s 1 ≤ ∑ i : Fin 3, deriv L s i.succ * deriv L s i.succ at hsq
      have ht0 := (hv s hs).2
      have heq : (deriv L s 1)^2 < (deriv L s 0)^2 := by nlinarith
      exact abs_lt_of_sq_lt_sq heq ht0
    have hxder (s : ℝ) (hs : s ∈ Ioo c.start c.finish) :
        HasDerivAt (fun t => L t 1) (deriv L s 1) s :=
      (axis 1).hasFDerivAt.comp_hasDerivAt s ((hsmooth s hs).differentiableAt (by simp)).hasDerivAt
    have hplus := strict_scalar c.ordered
      (((axis 0).continuous.comp L.continuous).add ((axis 1).continuous.comp L.continuous)).continuousOn
      _ (fun s hs => (ht s hs).add (hxder s hs))
      (fun s hs => by linarith [(abs_lt.mp (hstrict s hs)).1])
    have hminus := strict_scalar c.ordered
      (((axis 0).continuous.comp L.continuous).sub ((axis 1).continuous.comp L.continuous)).continuousOn
      _ (fun s hs => (ht s hs).sub (hxder s hs))
      (fun s hs => by linarith [(abs_lt.mp (hstrict s hs)).2])
    rw [← hL0]
    change L c.start 0 + L c.start 1 < L c.finish 0 + L c.finish 1 at hplus
    change L c.start 0 - L c.start 1 < L c.finish 0 - L c.finish 1 at hminus
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem lift_causal {p q : Spacetime} (h : orientation.Causal p q)
    {x : V₄} (hx : coverProj x=p) :
    ∃ y : V₄, coverProj y=q ∧ coverOrder x y := by
  induction h with
  | refl => exact ⟨x,hx,coverOrder_refl x⟩
  | @tail r q _ hstep ih =>
    obtain ⟨z,hz,hxz⟩ := ih
    obtain ⟨c,hc⟩ := hstep
    obtain ⟨y,hy,hzy,_⟩ := lift_piece c hc hz
    exact ⟨y,hy,coverOrder_trans hxz hzy⟩

theorem lift_chronological_x {p q : Spacetime} (h : orientation.Chronological p q)
    {x : V₄} (hx : coverProj x=p) :
    ∃ y : V₄, coverProj y=q ∧ |y 1-x 1| < y 0-x 0 := by
  induction h with
  | single h =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨y,hy,_,hs⟩ := lift_piece c hc.isFutureCausal hx
    exact ⟨y,hy,hs hc⟩
  | @tail r q _ hstep ih =>
    obtain ⟨z,hz,hxz⟩ := ih
    obtain ⟨c,hc⟩ := hstep
    obtain ⟨y,hy,_,hzy⟩ := lift_piece c hc.isFutureCausal hz
    refine ⟨y,hy,?_⟩
    calc
      |y 1-x 1| = |(y 1-z 1)+(z 1-x 1)| := by congr 1; ring
      _ ≤ |y 1-z 1|+|z 1-x 1| := abs_add_le _ _
      _ < y 0-x 0 := by linarith [hzy hc,hxz]

theorem cover_order_causal {x y : V₄} (h : coverOrder x y) :
    orientation.Causal (coverProj x) (coverProj y) := by
  by_cases he : x=y
  · rw [he]; exact Relation.ReflTransGen.refl
  let l : ℝ → V₄ := fun t => x+t • (y-x)
  have hsm : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) I₄ ∞ (coverProj ∘ l) :=
    projection_smooth.comp hsm.contMDiff
  let c : SmoothCurvePiece I₄ (coverProj x) (coverProj y) :=
    { start := 0,finish:=1,ordered:=by norm_num,curve:=coverProj ∘ l,
      start_eq:=by simp [l],finish_eq:=by simp [l],smooth:=fun t _ => hγ.contMDiffAt }
  apply Relation.ReflTransGen.single
  refine ⟨c,?_⟩
  intro t ht
  have hd : deriv l t = y-x := by
    have hd := ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (y-x)))
    simpa [l,Pi.add_apply,id_eq] using hd.deriv
  obtain ⟨g,hg⟩ := lift_velocity hsm.contDiffAt (Filter.Eventually.of_forall fun s => rfl)
  change metric.FutureCausalAt (orientation.field ((coverProj ∘ l) t))
    (curveVelocity (I := I₄) (coverProj ∘ l) t) ∧ curveVelocity (I := I₄) (coverProj ∘ l) t ≠ 0
  rw [hg,hd]
  refine ⟨(futureCausal_iff _ _).2 ⟨?_,?_⟩,?_⟩
  · rw [deck_preserves_pair,pair_self]
    have ht := coverOrder_time h
    unfold coverOrder at h
    change -(y 0-x 0)^2+‖spatial (y-x)‖^2 ≤ 0
    nlinarith [norm_nonneg (spatial (y-x))]
  · rw [deckLinear_eval]
    simpa using sub_nonneg.mpr (coverOrder_time h)
  · intro hzero
    have heq := deckLinear_sq g (y-x)
    rw [hzero,map_zero] at heq
    exact he (sub_eq_zero.mp heq.symm).symm

/-- Native causal precedence is equivalent to the existence of a genuinely
Minkowski-causally related endpoint lift. -/
theorem causal_iff_coverOrder {p q : Spacetime} {x : V₄} (hx : coverProj x=p) :
    orientation.Causal p q ↔ ∃ y : V₄, coverProj y=q ∧ coverOrder x y := by
  constructor
  · exact fun h => lift_causal h hx
  · rintro ⟨y,hy,h⟩
    rw [← hx,← hy]
    exact cover_order_causal h

theorem stronglyCausal : orientation.StronglyCausal := by
  intro p W oW hp
  obtain ⟨x,hx⟩ := π_covering.surjective p
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (oW.preimage π_covering.continuous) x (by simpa [hx] using hp)
  let V := coverProj '' Metric.ball x (ε/8)
  refine ⟨V,(MulAction.isOpenQuotientMap_quotientMk.isOpenMap) _ Metric.isOpen_ball,
      ⟨x,by simp [Metric.mem_ball,hε],hx⟩,?_ ,?_⟩
  · rintro q ⟨y,hy,rfl⟩
    apply hball
    exact Metric.ball_subset_ball (by linarith) hy
  · rintro a b ⟨a',ha',rfl⟩ ⟨b',hb',rfl⟩ P r hr
    obtain ⟨z,hz,haz⟩ := lift_causal (P.image_subset_causalDiamond hr).1 rfl
    have htime : z 0 ≤ b' 0 := by
      obtain ⟨w,hw,hzw⟩ := lift_causal (P.image_subset_causalDiamond hr).2 hz
      exact (coverOrder_time hzw).trans_eq (pi_time_eq hw)
    have ha := Metric.mem_ball.mp ha'
    have hb := Metric.mem_ball.mp hb'
    have hcoord (y : V₄) : |y 0-x 0| ≤ ‖y-x‖ := by
      have hs : (y 0-x 0)^2 ≤ ‖y-x‖^2 := by
        rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simpa only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs] using
          (Finset.single_le_sum (f := fun i : Fin 4 => (y i-x i)^2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (0:Fin 4)))
      exact abs_le_of_sq_le_sq hs (norm_nonneg _)

    have hta := abs_le.mp (hcoord a')
    have htb := abs_le.mp (hcoord b')
    have hbound := coverOrder_norm haz
    rw [dist_eq_norm] at ha hb
    have hzball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball,dist_eq_norm]
      calc
        ‖z-x‖ = ‖(z-a')+(a'-x)‖ := by congr 1; abel
        _ ≤ ‖z-a'‖+‖a'-x‖ := norm_add_le _ _
        _ < ε := by linarith
    rw [← hz]
    exact hball hzball

theorem globallyHyperbolic : IsGloballyHyperbolic orientation := by
  refine ⟨stronglyCausal,?_⟩
  intro p q
  obtain ⟨x,hx⟩ := π_covering.surjective p
  let B := 2*(time q-x 0)
  let C : Set V₄ := Metric.closedBall x B
  let K : Set (V₄ × V₄) :=
    (C ×ˢ C) ∩ {zw | coverOrder x zw.1 ∧ coverOrder zw.1 zw.2 ∧ coverProj zw.2=q}
  have hc : IsCompact C := isCompact_closedBall _ _
  have closed : IsClosed {zw : V₄ × V₄ |
      coverOrder x zw.1 ∧ coverOrder zw.1 zw.2 ∧ coverProj zw.2=q} := by
    unfold coverOrder
    exact (isClosed_le
      (spatial.continuous.comp (continuous_fst.sub continuous_const)).norm
      ((axis 0).continuous.comp continuous_fst |>.sub continuous_const)).inter
      ((isClosed_le
      (spatial.continuous.comp (continuous_snd.sub continuous_fst)).norm
      (((axis 0).continuous.comp continuous_snd).sub ((axis 0).continuous.comp continuous_fst))).inter
      (isClosed_eq (π_covering.continuous.comp continuous_snd) continuous_const))
  have hK : IsCompact K :=
    (hc.prod hc).of_isClosed_subset ((hc.prod hc).isClosed.inter closed) inter_subset_left
  have him : orientation.causalDiamond p q = (coverProj ∘ Prod.fst) '' K := by
    ext r
    constructor
    · intro hr
      obtain ⟨z,hz,hxz⟩ := lift_causal hr.1 hx
      obtain ⟨w,hw,hzw⟩ := lift_causal hr.2 hz
      have hxw := coverOrder_trans hxz hzw
      have htime : w 0 = time q := by rw [← hw,time_proj]
      have hzb : z ∈ C := by
        change dist z x ≤ B
        rw [dist_eq_norm]
        exact (coverOrder_norm hxz).trans (by dsimp [B]; linarith [coverOrder_time hzw])
      have hwb : w ∈ C := by
        change dist w x ≤ B
        rw [dist_eq_norm]
        exact (coverOrder_norm hxw).trans (by dsimp [B]; linarith)
      exact ⟨(z,w),⟨⟨hzb,hwb⟩,hxz,hzw,hw⟩,hz⟩
    · rintro ⟨⟨z,w⟩,⟨_,hxz,hzw,hw⟩,rfl⟩
      change orientation.Causal p (coverProj z) ∧ orientation.Causal (coverProj z) q
      rw [← hx,← hw]
      exact ⟨cover_order_causal hxz,cover_order_causal hzw⟩
  rw [him]
  exact hK.image (π_covering.continuous.comp continuous_fst)

end TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat
