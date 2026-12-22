module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
public import TruthMines.Core.Analysis.HyperbolicPDE.VariationalCauchy

/-!
# Strong Bochner representatives of weak time kinematics and dual momentum.
-/

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Differentiating terminal-zero tests detects every L¹ Bochner field. The
a.e. quantifier is shared by the whole vector; no separability of H is assumed. -/
theorem ae_eq_of_terminal_derivative_tests {s t : ℝ} {p q : ℝ → H}
    (hp : Integrable p (slab s t)) (hq : Integrable q (slab s t))
    (heq : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η t = 0 → ∀ z : H,
      (∫ r, deriv η r * inner ℝ (p r) z ∂slab s t) =
        ∫ r, deriv η r * inner ℝ (q r) z ∂slab s t) :
    p =ᵐ[slab s t] q := by
  apply ae_eq_of_integral_contDiff_smul_eq hp.locallyIntegrable hq.locallyIntegrable
  intro g hg hk
  let η := fun r => ∫ y in t..r, g y
  have hη (r : ℝ) : HasDerivAt η (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable t r)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have dη : deriv η = g := funext (fun r => (hη r).deriv)
  have cη : ContDiff ℝ 1 η := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hη r).differentiableAt, dη ▸ hg.continuous⟩
  have ht : η t = 0 := by simp [η]
  have ip := hp.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hk
  have iq := hq.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hk
  apply ext_inner_left ℝ
  intro z
  let L := innerSL ℝ z
  change L (∫ r, g r • p r ∂slab s t) = L (∫ r, g r • q r ∂slab s t)
  rw [← L.integral_comp_comm ip, ← L.integral_comp_comm iq]
  have h := heq η cη ht z
  rw [dη] at h
  simpa only [L, map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm z] using h

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Bochner primitive is absolutely continuous on the slab, without restricting the
Hilbert space to finite dimension or requesting a global integrable extension. -/
theorem bochner_primitive_ac {v : ℝ → E} {a b c : ℝ} (hv : IntervalIntegrable v volume a b)
    (hc : c ∈ uIcc a b) : AbsolutelyContinuousOnInterval (fun r => ∫ y in c..r, v y) a b := by
  let n := fun x => ‖v x‖
  have hn : AbsolutelyContinuousOnInterval (fun r => ∫ y in c..r, n y) a b :=
    hv.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at hn ⊢
  intro ε he
  obtain ⟨δ,hδ,h⟩ := hn ε he
  refine ⟨δ,hδ,fun S hS hlen => (Finset.sum_le_sum (fun i hi => ?_)).trans_lt (h S hS hlen)⟩
  obtain ⟨hx,hy⟩ := hS.1 i hi
  have i₁ := hv.mono_set (uIcc_subset_uIcc hc hx)
  have i₂ := hv.mono_set (uIcc_subset_uIcc hc hy)
  change dist (∫ y in c..(S.2 i).1, v y) (∫ y in c..(S.2 i).2, v y) ≤
    dist (∫ y in c..(S.2 i).1, ‖v y‖) (∫ y in c..(S.2 i).2, ‖v y‖)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left i₁ i₂,
    intervalIntegral.integral_interval_sub_left i₁.norm i₂.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Evaluation of a time-dependent bounded operator on an absolutely continuous vector
is absolutely continuous. Both operator and vector are bounded on the closed slab. -/
theorem ac_apply {a b : ℝ} {A : ℝ → E →L[ℝ] F} {u : ℝ → E}
    (hA : AbsolutelyContinuousOnInterval A a b) (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun r => A r (u r)) a b := by
  obtain ⟨C,hC⟩ := hA.exists_bound
  obtain ⟨D,hD⟩ := hu.exists_bound
  unfold AbsolutelyContinuousOnInterval at hA hu ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hu.const_mul C).add (hA.const_mul D))
  · exact .of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
  rw [eventually_inf_principal]
  filter_upwards with S hS
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hx,hy⟩ := hS.1 i hi
  let x := (S.2 i).1
  let y := (S.2 i).2
  change dist (A x (u x)) (A y (u y)) ≤ C * dist (u x) (u y) + D * dist (A x) (A y)
  calc
    _ ≤ dist (A x (u x)) (A x (u y)) + dist (A x (u y)) (A y (u y)) := dist_triangle _ _ _
    _ ≤ _ := add_le_add (((A x).dist_le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ hx) dist_nonneg)) <| by
      rw [dist_eq_norm,dist_eq_norm,mul_comm D]
      change ‖(A x - A y) (u y)‖ ≤ ‖A x - A y‖ * D
      exact ((A x - A y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD _ hy) (norm_nonneg _))

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A distributional first-order equation with an incoming boundary term fixes a single
Bochner representative. The same lemma controls pivot displacement and dual momentum. -/
theorem first_order_weak_primitive {s t : ℝ} (hst : s ≤ t) {p d : ℝ → H} {p₀ : H}
    (hip : Integrable p (slab s t)) (hid : Integrable d (slab s t))
    (heq : ∀ (η : ℝ → ℝ) (z : H), ContDiff ℝ 1 η → η t = 0 →
      Integrable (fun r => η r * inner ℝ (d r) z) (slab s t) ∧
      -(∫ r, deriv η r * inner ℝ (p r) z ∂slab s t) =
        (∫ r, η r * inner ℝ (d r) z ∂slab s t) + η s * inner ℝ p₀ z) :
    p =ᵐ[slab s t] fun r => p₀ + ∫ y in s..r, d y := by
  let P := fun r => ∫ y in s..r, d y
  let Q := fun r => p₀ + P r
  have hw : IntervalIntegrable d volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hid
  have acP : AbsolutelyContinuousOnInterval P s t := bochner_primitive_ac hw left_mem_uIcc
  have ac₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => p₀) s t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have acQ : AbsolutelyContinuousOnInterval Q s t := ac₀.add acP
  have iQ : IntervalIntegrable Q volume s t := acQ.continuousOn.intervalIntegrable
  apply ae_eq_of_terminal_derivative_tests hip
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 iQ)
  intro η dη ht z
  obtain ⟨iwz,weak⟩ := heq η z dη ht
  let L := innerSL ℝ z
  have hz (x : H) : L x = inner ℝ x z := real_inner_comm _ _
  have hcL : AbsolutelyContinuousOnInterval (fun r => L (Q r)) s t :=
    L.lipschitz.comp_absolutelyContinuousOnInterval acQ
  have wL : IntervalIntegrable (fun r => η r * L (d r)) volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
    change Integrable (fun r => η r * L (d r)) (slab s t)
    simpa only [hz] using iwz
  have qL : IntervalIntegrable (fun r => deriv η r * L (Q r)) volume s t :=
    ((contDiff_one_iff_deriv.mp dη).2.continuousOn.mul hcL.continuousOn).intervalIntegrable
  have H₁ := dη.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hcL
  have HD : (∫ r in s..t, deriv η r * L (Q r) + η r * deriv (fun z => L (Q z)) r) =
      ∫ r in s..t, deriv η r * L (Q r) + η r * L (d r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hw.ae_hasDerivAt_integral] with r hr hI
    have dP : HasDerivAt P (d r) r := hr (uIoc_subset_uIcc hI) s left_mem_uIcc
    have dQ : HasDerivAt Q (d r) r := dP.const_add _
    have dL : HasDerivAt (fun r => L (Q r)) (L (d r)) r :=
      L.hasFDerivAt.comp_hasDerivAt r dQ
    rw [dL.deriv]
  rw [HD, intervalIntegral.integral_add qL wL, intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le hst] at H₁
  have hQs : Q s = p₀ := by simp [Q,P]
  simp only [ht,hQs,zero_mul,zero_sub,hz] at H₁
  linarith

/-- ∥A(r)∥ is uniformly bounded on a finite slab, including for an infinite-dimensional
operator-valued field. Strong measurability of the evaluation does not demand a
second-countability instance for either Hilbert space. -/
theorem integrable_slab_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s t : ℝ}
    (A : ℝ → E →L[ℝ] F) (hA : Continuous A) {q : ℝ → E} (hq : Integrable q (slab s t)) :
    Integrable (fun r => A r (q r)) (slab s t) := by
  have compactSlab : IsCompact (uIcc s t) := isCompact_uIcc
  obtain ⟨C,hC⟩ := compactSlab.exists_bound_of_continuousOn hA.continuousOn
  have hmeas : AEStronglyMeasurable (fun r => A r (q r)) (slab s t) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hq.aestronglyMeasurable)
  apply (hq.norm.const_mul C).mono' hmeas
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
  exact ((A r).le_opNorm (q r)).trans (mul_le_mul_of_nonneg_right
    (hC r (Icc_subset_uIcc (Ioc_subset_Icc_self hr))) (norm_nonneg _))

/-- Initial displacement, with a single null set independent of the testing vector. -/
theorem pivot_primitive_from_solution {J : V →L[ℝ] H} {s t : ℝ} (hst : s ≤ t)
    {G : PrincipalForms J s t} {u₀ : V} {v₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (h : IsEnergySolution G u₀ v₀ f u w) :
    (fun r => J (u r)) =ᵐ[slab s t] fun r => J u₀ + ∫ y in s..r, w y :=
  first_order_weak_primitive hst (J.integrable_comp ((Lp.memLp u).integrable (by norm_num)))
    ((Lp.memLp w).integrable (by norm_num)) (fun η z dη ht => (h.1 η z dη ht).2)

/-- Momentum Riesz representative in V, not a request for an H-valued acceleration. -/
noncomputable def momentumAt (J : V →L[ℝ] H) (m : Form H) (w : H) : V :=
  J.adjoint ((InnerProductSpace.toDual ℝ H).symm (m w))

noncomputable def momentumRateAt (J : V →L[ℝ] H) (a : Form V) (u : V) (f : H) : V :=
  J.adjoint f - (InnerProductSpace.toDual ℝ V).symm (a u)

theorem momentumAt_pair (J : V →L[ℝ] H) (m : Form H) (w : H) (z : V) :
    inner ℝ (momentumAt J m w) z = m w (J z) := by
  rw [momentumAt, J.adjoint_inner_left]
  exact InnerProductSpace.toDual_symm_apply

theorem momentumRateAt_pair (J : V →L[ℝ] H) (a : Form V) (u : V) (f : H) (z : V) :
    inner ℝ (momentumRateAt J a u f) z = inner ℝ f (J z) - a u z := by
  rw [momentumRateAt, inner_sub_left, J.adjoint_inner_left]
  rw [InnerProductSpace.toDual_symm_apply]

/-- True momentum is AC in V′ (identified by Riesz with V); testing only at each fixed z
a.e. is not silently promoted to a shared a.e. identity. -/
theorem momentum_primitive_from_solution {J : V →L[ℝ] H} {s t : ℝ} (hst : s ≤ t)
    {G : PrincipalForms J s t} {u₀ : V} {v₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (h : IsEnergySolution G u₀ v₀ f u w) :
    (fun r => momentumAt J (G.mass r) (w r)) =ᵐ[slab s t]
      fun r => momentumAt J (G.mass s) v₀ +
        ∫ y in s..r, momentumRateAt J (G.stiffness y) (u y) (f y) := by
  have iw : Integrable (w : ℝ → H) (slab s t) := (Lp.memLp w).integrable (by norm_num)
  have iu : Integrable (u : ℝ → V) (slab s t) := (Lp.memLp u).integrable (by norm_num)
  have ifc : Integrable (f : ℝ → H) (slab s t) := (Lp.memLp f).integrable (by norm_num)
  have ip := J.adjoint.integrable_comp ((InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    (integrable_slab_eval G.mass G.mass_c1.continuous iw))
  have ir := (J.adjoint.integrable_comp ifc).sub
    ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (integrable_slab_eval G.stiffness G.stiffness_c1.continuous iu))
  apply first_order_weak_primitive (p := fun r => momentumAt J (G.mass r) (w r))
    (d := fun r => momentumRateAt J (G.stiffness r) (u r) (f r))
    (p₀ := momentumAt J (G.mass s) v₀) hst ip ir
  intro η z dη ht
  let φ := fun r => η r • z
  have cφ : ContDiff ℝ 1 φ := dη.smul contDiff_const
  have dφ (r : ℝ) : deriv φ r = deriv η r • z :=
    ((((contDiff_one_iff_deriv.mp dη).1 r).hasDerivAt).smul_const z).deriv
  obtain ⟨im,ia,iForce,eq⟩ := h.2 φ cφ (by simp [φ,ht])
  simp only [dφ,φ,map_smul,smul_eq_mul,real_inner_smul_right] at im ia iForce eq
  simp only [momentumAt_pair, momentumRateAt_pair, mul_sub]
  refine ⟨?_, ?_⟩
  · exact iForce.sub' ia
  · rw [integral_sub iForce ia]
    linarith

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
