module

import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyCoercivity
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyPrimitive
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyTrajectory

/-!
# Observability on genuine weighted trial trajectories.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Interval

noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem continuousL2Profile_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ} (x : TimeL2 E s t) (v : C(ℝ,E)) :
    Integrable (fun r => inner ℝ (x r) (v r)) (slab s t) ∧
      inner ℝ x (timeLpLinear E s t v) = ∫ r, inner ℝ (x r) (v r) ∂slab s t := by
  let y := timeLpLinear E s t v
  have h : (fun r => inner ℝ (x r) (y r)) =ᵐ[slab s t] fun r => inner ℝ (x r) (v r) := by
    filter_upwards [timeLpLinear_ae s t v] with r hr
    exact congrArg (fun a => inner ℝ (x r) a) hr
  exact ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) x y).congr h, integral_congr_ae h⟩

def kinematicProbe (J : V →L[ℝ] H) (s t : ℝ) (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η) (z : H) :
    timePhase V H s t := WithLp.toLp 2
      (timeLpLinear V s t ⟨fun r => deriv η r • J.adjoint z,
        (contDiff_one_iff_deriv.mp dη).2.smul continuous_const⟩,
       timeLpLinear H s t ⟨fun r => η r • z, dη.continuous.smul continuous_const⟩)

theorem kinematicProbe_pair {s t : ℝ} (J : V →L[ℝ] H) (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η)
    (z : H) (q : timePhase V H s t) :
    Integrable (fun r => deriv η r * inner ℝ (J ((WithLp.ofLp q).1 r)) z) (slab s t) ∧
    Integrable (fun r => η r * inner ℝ ((WithLp.ofLp q).2 r) z) (slab s t) ∧
    inner ℝ q (kinematicProbe J s t η dη z) =
      (∫ r, deriv η r * inner ℝ (J ((WithLp.ofLp q).1 r)) z ∂slab s t) +
        ∫ r, η r * inner ℝ ((WithLp.ofLp q).2 r) z ∂slab s t := by
  let a : C(ℝ,V) := ⟨fun r => deriv η r • J.adjoint z,
      (contDiff_one_iff_deriv.mp dη).2.smul continuous_const⟩
  let b : C(ℝ,H) := ⟨fun r => η r • z,dη.continuous.smul continuous_const⟩
  obtain ⟨ia,ha⟩ := continuousL2Profile_pair (WithLp.ofLp q).1 a
  obtain ⟨ib,hb⟩ := continuousL2Profile_pair (WithLp.ofLp q).2 b
  simp only [a, b, ContinuousMap.coe_mk, real_inner_smul_right, J.adjoint_inner_right] at ia ib ha hb
  refine ⟨ia, ib, ?_⟩
  exact ha ▸ hb ▸ rfl

private theorem smooth_kinematic {s t : ℝ} (hst : s ≤ t) (J : V →L[ℝ] H)
    (q : zeroPaths V s) (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η) (ht : η t = 0) (z : H) :
    inner ℝ (trialPair J s t s q) (kinematicProbe J s t η dη z) = 0 := by
  rw [(kinematicProbe_pair J η dη z _).2.2]
  let a := fun r => deriv η r * inner ℝ (J (q.val.1 r)) z
  let b := fun r => η r * inner ℝ (J (q.val.2 r)) z
  have p1 := timeLpLinear_ae s t (pathValues s q)
  have p2 := timeLpLinear_ae s t (pathVelocities J s q)
  have eq1 : (∫ r, deriv η r * inner ℝ (J ((WithLp.ofLp (trialPair J s t s q)).1 r)) z ∂slab s t) =
      ∫ r, a r ∂slab s t := by
    apply integral_congr_ae
    filter_upwards [p1] with r hr
    exact congrArg (fun v => deriv η r * inner ℝ (J v) z) hr
  have eq2 : (∫ r, η r * inner ℝ ((WithLp.ofLp (trialPair J s t s q)).2 r) z ∂slab s t) =
      ∫ r, b r ∂slab s t := by
    apply integral_congr_ae
    filter_upwards [p2] with r hr
    exact congrArg (fun v => η r * inner ℝ v z) hr
  rw [eq1, eq2]
  have Ph (r : ℝ) : HasDerivAt (fun t => inner ℝ (J (q.val.1 t)) z)
      (inner ℝ (J (q.val.2 r)) z) r := by
    have hq : HasDerivAt (fun y => J (q.val.1 y)) (J (q.val.2 r)) r :=
      J.hasFDerivAt.comp_hasDerivAt r (q.property.2.1 r)
    simpa only [inner_zero_right, zero_add] using (hq.inner ℝ (hasDerivAt_const r z))
  have ia : IntervalIntegrable a volume s t :=
    ((contDiff_one_iff_deriv.mp dη).2.mul ((J.continuous.comp (zeroPaths_continuous q)).inner
      continuous_const)).intervalIntegrable s t
  have ib : IntervalIntegrable b volume s t :=
    (dη.continuous.mul ((J.continuous.comp q.property.1).inner continuous_const)).intervalIntegrable s t
  have D := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => η r * inner ℝ (J (q.val.1 r)) z) (f' := fun r => a r + b r)
    (fun r _ => (((contDiff_one_iff_deriv.mp dη).1 r).hasDerivAt).mul (Ph r)) (ia.add ib)
  rw [intervalIntegral.integral_add ia ib, intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le hst] at D
  simpa [ht, q.property.2.2] using D

/-- Every element of the *constructed* zero-initial trajectory graph obeys the true
distributional kinematic identity including its incoming boundary condition. -/
theorem trialGraph_kinematic {s t : ℝ} (hst : s ≤ t) (J : V →L[ℝ] H) (x : trialGraph J s t)
    (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η) (ht : η t = 0) (z : H) :
    Integrable (fun r => deriv η r * inner ℝ (J ((WithLp.ofLp x.val).1 r)) z) (slab s t) ∧
    Integrable (fun r => η r * inner ℝ ((WithLp.ofLp x.val).2 r) z) (slab s t) ∧
    -(∫ r, deriv η r * inner ℝ (J ((WithLp.ofLp x.val).1 r)) z ∂slab s t) =
      ∫ r, η r * inner ℝ ((WithLp.ofLp x.val).2 r) z ∂slab s t := by
  let L := innerSL ℝ (kinematicProbe J s t η dη z)
  have hd : (trialPair J s t s).range ≤ L.ker := by
    rintro q ⟨p,rfl⟩
    rw [LinearMap.mem_ker]
    change inner ℝ (kinematicProbe J s t η dη z) (trialPair J s t s p) = 0
    rw [real_inner_comm]
    exact smooth_kinematic hst J p η dη ht z
  have hmem := (trialPair J s t s).range.topologicalClosure_minimal hd L.isClosed_ker x.property
  have hz : inner ℝ x.val (kinematicProbe J s t η dη z) = 0 := by
    rw [real_inner_comm]; exact hmem
  obtain ⟨ia,ib,hi⟩ := kinematicProbe_pair J η dη z x.val
  refine ⟨ia,ib, ?_⟩
  linarith

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem time_profile_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s t : ℝ) (g : C(ℝ,E)) : ‖timeLpLinear E s t g‖^2 = ∫ r, ‖g r‖^2 ∂slab s t := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeLpLinear_ae s t g] with r hr
  rw [hr, real_inner_self_eq_norm_sq]

theorem time_profile_L1_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s t : ℝ) (g : C(ℝ,E)) :
    (∫ r, ‖g r‖ ∂slab s t) ≤ ‖timeLpLinear ℝ s t 1‖ * ‖timeLpLinear E s t g‖ := by
  let n : C(ℝ,ℝ) := ⟨fun r => ‖g r‖, g.continuous.norm⟩
  have hn2 : ‖timeLpLinear ℝ s t n‖^2 = ‖timeLpLinear E s t g‖^2 := by
    rw [time_profile_norm_sq,time_profile_norm_sq]
    simp [n]
  have hn : ‖timeLpLinear ℝ s t n‖ = ‖timeLpLinear E s t g‖ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans
      ((congrArg Real.sqrt hn2).trans (Real.sqrt_sq (norm_nonneg _)))
  have h : inner ℝ (timeLpLinear ℝ s t 1) (timeLpLinear ℝ s t n) =
    ∫ r, ‖g r‖ ∂slab s t := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [timeLpLinear_ae s t (1 : C(ℝ,ℝ)), timeLpLinear_ae s t n] with r h1 hn
    rw [h1, hn]
    simp [n, Real.inner_apply]
  rw [← h, ← hn]
  exact real_inner_le_norm _ _

/-- Every time slice (including the terminal one) of the pivot primitive is controlled by
the L² pivot norm of the original smooth test; no spatial Poincaré inequality is needed. -/
theorem primitive_pivot_bound {s t r k : ℝ} (hr : r ∈ Icc s t) (hk : 0 ≤ k)
    (J : V →L[ℝ] H) (v : C(ℝ,V)) :
    ‖J (forwardPrimitive s k v r)‖ ≤
      Real.exp (k*t) * (‖timeLpLinear ℝ s t 1‖ *
        ‖timeLpLinear H s t ⟨J ∘ v, J.continuous.comp v.continuous⟩‖) := by
  let w : C(ℝ,H) := ⟨J ∘ v, J.continuous.comp v.continuous⟩
  have hw : Continuous (fun z : ℝ => ‖w z‖) := w.continuous.norm
  have he : Continuous (fun x : ℝ => Real.exp (k*x)) := Real.continuous_exp.comp
    (continuous_const.mul continuous_id)
  have hw0 (z : ℝ) : 0 ≤ ‖w z‖ := norm_nonneg _
  have hvD : IntervalIntegrable (fun z => Real.exp (k*z) • v z) volume s r :=
    (he.smul v.continuous).intervalIntegrable _ _
  have hw1 (z : ℝ) : J (Real.exp (k*z) • v z) = Real.exp (k*z) • w z := by
    exact J.map_smul _ _
  unfold forwardPrimitive
  rw [← J.intervalIntegral_comp_comm hvD]
  calc
    ‖∫ z in s..r, J (Real.exp (k*z) • v z)‖ ≤ ∫ z in s..r, ‖J (Real.exp (k*z) • v z)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr.1
    _ = ∫ z in s..r, Real.exp (k*z) * ‖w z‖ := by
      apply intervalIntegral.integral_congr
      intro z _
      change ‖J (Real.exp (k*z) • v z)‖ = Real.exp (k*z) * ‖w z‖
      rw [hw1 z, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ ∫ z in s..r, Real.exp (k*t) * ‖w z‖ :=
      intervalIntegral.integral_mono_on hr.1 ((he.mul hw).intervalIntegrable _ _)
        ((continuous_const.mul hw).intervalIntegrable _ _) fun z hz =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hz.2.trans hr.2) hk)) (hw0 z)
    _ ≤ Real.exp (k*t) * ∫ z in s..t, ‖w z‖ := by
      rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact intervalIntegral.integral_mono_interval (le_refl s) hr.1 hr.2
        (ae_of_all _ hw0) (hw.intervalIntegrable s t)
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le (hr.1.trans hr.2)]
      exact mul_le_mul_of_nonneg_left (time_profile_L1_le s t w) (Real.exp_pos _).le

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- All four *unweighted* terms that enter the transposition estimate. In particular the
energy form, rather than the full V norm, is used at the endpoint and in spacetime. -/
def observed (J : V →L[ℝ] H) {s t : ℝ} (G : PrincipalForms J s t) (k : ℝ) (v : ℝ → V) : ℝ :=
  let U := forwardPrimitive s k v
  ‖J (v s)‖^2 + G.stiffness t (U t) (U t) +
    ∫ r in s..t, ‖J (v r)‖^2 + G.stiffness r (U r) (U r)

/-- Fixed coefficients yield a single positive observation constant valid for *every*
terminal-zero time test. The two positive endpoint terms and both bulk controls survive
removal of the exponential weights. -/
theorem unweighted_observation {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t)
    (hst : s ≤ t) : ∃ k δ : ℝ, 0 ≤ k ∧ 0 < δ ∧ ∀ (v : ℝ → V),
      ContDiff ℝ 1 v → v t = 0 →
      δ * observed J G k v ≤
        2 * ∫ r in s..t, primitiveWork J G.mass G.stiffness v (deriv v)
          (forwardPrimitive s k v) k r := by
  obtain ⟨c, hc, hm⟩ := G.mass_coercive
  obtain ⟨K, hK, hKg⟩ := G.growth
  let k := K+1
  have hk : 0 ≤ k := by dsimp [k]; linarith
  let δ := min (Real.exp (k*s)*c) (Real.exp (-(k*t)))
  have hδ : 0 < δ := lt_min (mul_pos (Real.exp_pos _) hc) (Real.exp_pos _)
  have d₁ : δ ≤ Real.exp (k*s)*c := min_le_left _ _
  have d₂ : δ ≤ Real.exp (-(k*t)) := min_le_right _ _
  refine ⟨k,δ,hk,hδ,?_⟩
  intro v hv hvt
  let U := forwardPrimitive s k v
  let Y := fun r => J (v r)
  let a := fun r => G.stiffness r (U r) (U r)
  let m := fun r => G.mass r (Y r) (Y r)
  have dmass (r : ℝ) (hr : r ∈ Icc s t) : δ * ‖Y r‖^2 ≤ Real.exp (k*r) * m r := by
    have h : c * ‖Y r‖^2 ≤ m r := hm r hr (Y r)
    have h0 : 0 ≤ m r := (mul_nonneg hc.le (sq_nonneg _)).trans h
    calc
      δ * ‖Y r‖^2 ≤ (Real.exp (k*s)*c) * ‖Y r‖^2 :=
        mul_le_mul_of_nonneg_right d₁ (sq_nonneg _)
      _ = Real.exp (k*s) * (c*‖Y r‖^2) := by ring
      _ ≤ Real.exp (k*s) * m r := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.1 hk)) h0
  have dstiff (r : ℝ) (hr : r ∈ Icc s t) : δ * a r ≤ Real.exp (-(k*r)) * a r := by
    exact mul_le_mul_of_nonneg_right
      (d₂.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hr.2 hk))))
      (G.stiffness_nonneg r hr (U r))
  have hY : Continuous Y := J.continuous.comp hv.continuous
  have hU : Continuous U := continuous_iff_continuousAt.mpr fun r =>
    (primitive_hasDerivAt s k v hv.continuous r).continuousAt
  have ha : Continuous a := (G.stiffness_c1.continuous.clm_apply hU).clm_apply hU
  have he : Continuous (fun r : ℝ => Real.exp (k*r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have he' : Continuous (fun r : ℝ => Real.exp (-(k*r))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hi : IntervalIntegrable (fun r => ‖Y r‖^2+a r) volume s t :=
    ((hY.norm.pow 2).add ha).intervalIntegrable _ _
  have hf : IntervalIntegrable (frontDiagonal J G.mass G.stiffness v U k) volume s t :=
    ((he.mul ((G.mass_c1.continuous.clm_apply hY).clm_apply hY)).add (he'.mul ha)).intervalIntegrable _ _
  have hb := intervalIntegral.integral_mono_on hst (hi.const_mul δ) hf
    (fun r hr => by
      change δ * (‖Y r‖^2 + a r) ≤ Real.exp (k*r)*m r + Real.exp (-(k*r))*a r
      rw [mul_add]
      exact add_le_add (dmass r hr) (dstiff r hr))
  rw [intervalIntegral.integral_const_mul] at hb
  have hs := dmass s (left_mem_Icc.mpr hst)
  have ht := dstiff t (right_mem_Icc.mpr hst)
  have H₀ := forward_primitive_coercivity G hst v hv hvt K k hKg
  have hk' : k - K = 1 := by dsimp [k]; ring
  rw [hk', one_mul] at H₀
  calc
    δ * observed J G k v =
      (δ * ‖Y s‖^2 + δ*a t) + δ * (∫ r in s..t, ‖Y r‖^2 + a r) := by
        dsimp [observed, Y, a, U]; ring
    _ ≤ _ := (add_le_add (add_le_add hs ht) hb).trans H₀

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def primitiveTrial {t : ℝ} (s k : ℝ) (φ : zeroPaths V t) : zeroPaths V s :=
  ⟨(forwardPrimitive s k φ.val.1, fun r => Real.exp (k*r) • φ.val.1 r),
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (zeroPaths_continuous φ),
    fun r => primitive_hasDerivAt s k φ.val.1 (zeroPaths_continuous φ) r,
    by simp [forwardPrimitive]⟩

def smoothInTrialGraph (J : V →L[ℝ] H) (s t : ℝ) (q : zeroPaths V s) : trialGraph J s t :=
  ⟨trialPair J s t s q, (trialPair J s t s).range.le_topologicalClosure (LinearMap.mem_range_self _ _)⟩

/-- The test pairing used in the forward coercivity identity is *exactly* the Hilbert
pairing on the actual closed graph, not a norm-equivalent substitute. -/
theorem primitive_adjoint_diagonal {s t : ℝ} (hst : s ≤ t) {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) (φ : zeroPaths V t) (k : ℝ) :
    inner ℝ (smoothInTrialGraph J s t (primitiveTrial s k φ)) (adjointOnTrial G φ) =
      ∫ r in s..t, primitiveWork J G.mass G.stiffness φ.val.1 φ.val.2
        (forwardPrimitive s k φ.val.1) k r := by
  let U := primitiveTrial s k φ
  let X := smoothInTrialGraph J s t U
  let A := fun r => G.stiffness r (φ.val.1 r) (U.val.1 r)
  let M := fun r => G.mass r (J (φ.val.2 r)) (J (U.val.2 r))
  have ea := timeLpLinear_ae s t (pathValues s U)
  have em := timeLpLinear_ae s t (pathVelocities J s U)
  have ca : Continuous A := ((G.stiffness_c1.continuous.clm_apply (zeroPaths_continuous φ)).clm_apply
    (zeroPaths_continuous U))
  have cm : Continuous M := ((G.mass_c1.continuous.clm_apply (J.continuous.comp φ.property.1)).clm_apply
    (J.continuous.comp U.property.1))
  rw [adjoint_is_variational_form]
  change (∫ r, G.stiffness r (φ.val.1 r) ((WithLp.ofLp X.val).1 r) ∂slab s t) -
      (∫ r, G.mass r (J (φ.val.2 r)) ((WithLp.ofLp X.val).2 r) ∂slab s t) = _
  have hA : (∫ r, G.stiffness r (φ.val.1 r) ((WithLp.ofLp X.val).1 r) ∂slab s t) =
      ∫ r,A r ∂slab s t := by
    apply integral_congr_ae; filter_upwards [ea] with r hr
    exact congrArg (fun x => G.stiffness r (φ.val.1 r) x) hr
  have hM : (∫ r, G.mass r (J (φ.val.2 r)) ((WithLp.ofLp X.val).2 r) ∂slab s t) =
      ∫ r,M r ∂slab s t := by
    apply integral_congr_ae; filter_upwards [em] with r hr
    exact congrArg (fun x => G.mass r (J (φ.val.2 r)) x) hr
  rw [hA, hM, ← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cm.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r hr
  have h := uIcc_of_le hst ▸ hr
  change G.stiffness r (φ.val.1 r) (forwardPrimitive s k φ.val.1 r) -
      G.mass r (J (φ.val.2 r)) (J (Real.exp (k*r) • φ.val.1 r)) = _
  rw [G.stiffness_symmetric r h, map_smul, map_smul, smul_eq_mul, G.mass_symmetric r h (J (φ.val.2 r))]
  unfold primitiveWork
  ring

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For fixed coefficients there is a uniform *trial graph and endpoint* estimate under
spatial ellipticity only modulo the pivot norm. This is the step that prevents the
kernel of the spatial energy (e.g. spatial constants) from being silently excluded. -/
theorem primitive_observed_controls {J : V →L[ℝ] H} {s t : ℝ}
    (G : PrincipalForms J s t) (hst : s ≤ t) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : C(ℝ,V)),
      let U := forwardPrimitive s k v
      let Z := observed J G k v
      ‖U t‖^2 ≤ C*Z ∧ (∫ r in s..t, ‖U r‖^2) ≤ C*Z ∧
        (∫ r in s..t, ‖J (v r)‖^2) ≤ Z ∧ ‖J (v s)‖^2 ≤ Z := by
  obtain ⟨p,hp,hP⟩ := G.elliptic
  let L : ℝ := Real.exp (k*t) * ‖timeLpLinear ℝ s t 1‖
  let C := (1 + (1+(t-s))*L^2)/p
  have hst' : 0 ≤ t-s := sub_nonneg.mpr hst
  have hL : 0 ≤ L := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hC : 0 ≤ C := div_nonneg (by positivity) hp.le
  refine ⟨C,hC,?_⟩
  intro v
  let U := forwardPrimitive s k v
  let Y : C(ℝ,H) := ⟨J ∘ v,J.continuous.comp v.continuous⟩
  let A := fun r => G.stiffness r (U r) (U r)
  let Z := observed J G k v
  let I := ∫ r in s..t, ‖Y r‖^2
  let D := ∫ r in s..t, A r
  have hU : Continuous U := continuous_iff_continuousAt.mpr fun r =>
    (primitive_hasDerivAt s k v v.continuous r).continuousAt
  have hA : Continuous A := (G.stiffness_c1.continuous.clm_apply hU).clm_apply hU
  have hY : Continuous (fun r => ‖Y r‖^2) := Y.continuous.norm.pow 2
  have i0 : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hst fun _ => sq_nonneg _
  have hA0 (r) (hr : r ∈ Icc s t) : 0 ≤ A r := G.stiffness_nonneg _ hr _
  have hAt : 0 ≤ A t := hA0 _ (right_mem_Icc.mpr hst)
  have d0 : 0 ≤ D := intervalIntegral.integral_nonneg hst hA0
  have hZ : Z = ‖Y s‖^2 + A t + (I+D) := by
    exact congrArg (fun a => ‖Y s‖^2 + A t + a)
      (intervalIntegral.integral_add (hY.intervalIntegrable _ _) (hA.intervalIntegrable _ _))
  have iZ : I ≤ Z := by rw [hZ]; linarith [sq_nonneg ‖Y s‖]
  have dZ : D ≤ Z := by rw [hZ]; linarith [sq_nonneg ‖Y s‖]
  have atZ : A t ≤ Z := by rw [hZ]; linarith [sq_nonneg ‖Y s‖]
  have z0 : 0 ≤ Z := i0.trans iZ
  have lI : ‖timeLpLinear H s t Y‖^2 = I := by
    rw [time_profile_norm_sq]; exact (intervalIntegral.integral_of_le hst).symm
  have hYUt (r) (hr : r ∈ Icc s t) : ‖J (U r)‖^2 ≤ L^2 * I := by
    have h₀ := primitive_pivot_bound hr hk J v
    have h : ‖J (U r)‖ ≤ L * ‖timeLpLinear H s t Y‖ := by
      simpa only [L, mul_assoc] using h₀
    calc
      _ ≤ (L*‖timeLpLinear H s t Y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by rw [mul_pow,lI]
  have hE (r) (hr : r ∈ Icc s t) : p * ‖U r‖^2 ≤ A r + L^2*I :=
    (hP r hr (U r)).trans (add_le_add (le_refl (A r)) (hYUt r hr))
  have hE₁ := hE _ (right_mem_Icc.mpr hst)
  have hE₂ := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hst
    (((hU.norm.pow 2).intervalIntegrable _ _).const_mul p)
    ((hA.add continuous_const).intervalIntegrable _ _) hE
  change (∫ r in s..t, p * ‖U r‖^2) ≤ ∫ r in s..t, A r + L^2*I at hE₂
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hA.intervalIntegrable s t) (intervalIntegrable_const),intervalIntegral.integral_const,smul_eq_mul] at hE₂
  have hCeq : p*C = 1 + (1+(t-s))*L^2 := by simp [C, hp.ne', mul_div_cancel₀]
  have hLZ : L^2 * I ≤ L^2 * Z := mul_le_mul_of_nonneg_left iZ (sq_nonneg _)
  have hLZ' := mul_le_mul_of_nonneg_left hLZ hst'
  have pos₁ := mul_nonneg (sq_nonneg L) z0
  have pos₂ := mul_nonneg hst' pos₁
  change ‖U t‖^2 ≤ C*Z ∧ (∫ r in s..t, ‖U r‖^2) ≤ C*Z ∧ I ≤ Z ∧ ‖Y s‖^2 ≤ Z
  have target : p*(C*Z) = Z + L^2*Z + (t-s)*(L^2*Z) := by
    rw [← mul_assoc,hCeq]; ring
  refine ⟨(mul_le_mul_iff_right₀ hp).mp ?_,(mul_le_mul_iff_right₀ hp).mp ?_,iZ,?_⟩
  · rw [target]; linarith
  · rw [target]; change p * (∫ r in s..t, ‖U r‖^2) ≤ D+(t-s)*(L^2*I) at hE₂; linarith
  · rw [hZ]; linarith

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quantitative Smithies/Lions transposition cancellation at the level of one test.
A null observation is allowed and is never divided by. -/
private theorem sqrt_observation_bound {δ C Z A X : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hXX : X^2 ≤ C*Z) (hZX : δ*Z ≤ 2*X*A) :
    Real.sqrt Z ≤ (2*Real.sqrt C/δ)*A := by
  have hx : X ≤ Real.sqrt C*Real.sqrt Z := by
    have hsq := Real.sqrt_le_sqrt hXX
    rwa [Real.sqrt_sq hX,Real.sqrt_mul hC] at hsq
  by_cases hz : Real.sqrt Z = 0
  · rw [hz]; positivity
  have hz' : 0 < Real.sqrt Z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  have hh : δ * Real.sqrt Z * Real.sqrt Z ≤ (2*Real.sqrt C*A) * Real.sqrt Z := by
    calc
      _ = δ*Z := by rw [mul_assoc,Real.mul_self_sqrt hZ]
      _ ≤ 2*X*A := hZX
      _ ≤ 2*(Real.sqrt C*Real.sqrt Z)*A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) hA
      _ = _ := by ring
  have hh' := (mul_le_mul_iff_left₀ hz').mp hh
  calc
    Real.sqrt Z ≤ (2*Real.sqrt C*A)/δ := (le_div_iff₀ hδ).2 (by linarith)
    _ = _ := by ring

/-- On the actual smooth primitive in the trial graph, its Hilbert norm is controlled
by the entire observed energy (even with a stiffness kernel). -/
theorem primitive_trial_observation {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t)
    (hst : s ≤ t) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : zeroPaths V t,
      ‖smoothInTrialGraph J s t (primitiveTrial s k φ)‖^2 ≤ C * observed J G k φ.val.1 := by
  obtain ⟨B,hB,ctrl⟩ := primitive_observed_controls G hst hk
  let e := Real.exp (k*t)
  refine ⟨B+e^2,add_nonneg hB (sq_nonneg e),?_⟩
  intro φ
  let U := primitiveTrial s k φ
  let X := smoothInTrialGraph J s t U
  let Y := fun r => J (φ.val.1 r)
  let Jd := fun r => J (U.val.2 r)
  let Z := observed J G k φ.val.1
  have cy : Continuous Y := J.continuous.comp (zeroPaths_continuous φ)
  have cj : Continuous Jd := J.continuous.comp U.property.1
  have hctrl := ctrl (pathValues t φ)
  have hUd : (∫ r in s..t, ‖U.val.1 r‖^2) ≤ B*Z := hctrl.2.1
  have hY : (∫ r in s..t, ‖Y r‖^2) ≤ Z := hctrl.2.2.1
  have hJb (r : ℝ) (hr : r ∈ Icc s t) : ‖Jd r‖^2 ≤ e^2 * ‖Y r‖^2 := by
    have he : Real.exp (k*r) ≤ e :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hk)
    change ‖J (Real.exp (k*r) • φ.val.1 r)‖^2 ≤ _
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (sq_nonneg _)
  have hv := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hst
    ((cj.norm.pow 2).intervalIntegrable s t)
    (((cy.norm.pow 2).intervalIntegrable s t).const_mul (e^2)) hJb
  rw [intervalIntegral.integral_const_mul] at hv
  have H : ‖X‖^2 = (∫ r in s..t, ‖U.val.1 r‖^2) + ∫ r in s..t, ‖Jd r‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (X.val) (X.val) = _
    rw [WithLp.prod_inner_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    change ‖timeLpLinear V s t (pathValues s U)‖^2 + ‖timeLpLinear H s t (pathVelocities J s U)‖^2 = _
    rw [time_profile_norm_sq,time_profile_norm_sq,intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_of_le hst]
    rfl
  change ‖X‖^2 ≤ (B+e^2)*Z
  rw [H,add_mul]
  exact add_le_add hUd (hv.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))

/-- The true projected adjoint controls the scalar observations of all smooth terminal
tests. This is the inf-sup step; surjectivity of the PDE is not among its hypotheses. -/
theorem adjoint_observes_tests {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t)
    (hst : s ≤ t) : ∃ k C : ℝ, 0 ≤ k ∧ 0 ≤ C ∧ ∀ φ : zeroPaths V t,
      Real.sqrt (observed J G k φ.val.1) ≤ C * ‖adjointOnTrial G φ‖ := by
  obtain ⟨k,δ,hk,hδ,lower⟩ := unweighted_observation G hst
  obtain ⟨B,hB,ctrl⟩ := primitive_trial_observation G hst hk
  obtain ⟨_,_,obs⟩ := primitive_observed_controls G hst hk
  refine ⟨k,2*Real.sqrt B/δ,hk,by positivity,?_⟩
  intro φ
  let X := smoothInTrialGraph J s t (primitiveTrial s k φ)
  have hZ : 0 ≤ observed J G k φ.val.1 := (sq_nonneg _).trans (obs (pathValues t φ)).2.2.2
  have hl := lower φ.val.1 (zeroPaths_contDiff φ) φ.property.2.2
  have hd : deriv φ.val.1 = φ.val.2 := funext (fun x => (φ.property.2.1 x).deriv)
  rw [hd,← primitive_adjoint_diagonal hst G φ k] at hl
  apply sqrt_observation_bound hδ hB hZ (norm_nonneg _) (norm_nonneg X) (ctrl φ)
  exact hl.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (real_inner_le_norm X (adjointOnTrial G φ)) (show (0:ℝ)≤2 by norm_num))

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
