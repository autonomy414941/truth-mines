module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongDuality
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongCutoffs
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Distributional energy balance for every weak variational Cauchy solution

No energy trace is assumed here: norm-valued time localization of the two actual
primitives permits the centered time difference test at weak regularity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Interval
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
open Function
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem slab_eval_memLp {s t : ℝ} (A : ℝ → E →L[ℝ] F) (hc : Continuous A)
    {x : ℝ → E} (hx : MemLp x 2 (slab s t)) : MemLp (fun r => A r (x r)) 2 (slab s t) := by
  obtain ⟨C,h⟩ := (isCompact_uIcc (a:=s) (b:=t)).exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.of_le_mul (c:=C) hx ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hc.aestronglyMeasurable.prodMk hx.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
  exact ((A r).le_opNorm (x r)).trans (mul_le_mul_of_nonneg_right
    (h r (Icc_subset_uIcc (Ioc_subset_Icc_self hr))) (norm_nonneg _))

def weightedFormRate (η : ℝ → ℝ) (A : ℝ → Form E) (r : ℝ) : Form E :=
  η r • deriv A r + deriv η r • A r

theorem weightedForm_regular {s t : ℝ} (η : ℝ → ℝ) (A : ℝ → Form E)
    (dη : ContDiff ℝ 1 η) (dA : ContDiff ℝ 1 A) (hs : tsupport η ⊆ Ioo s t)
    (sym : ∀ r ∈ Icc s t, ∀ v z, A r v z = A r z v) :
    (∃ C : ℝ, ∀ r, ‖η r • A r‖ ≤ C) ∧ (∃ k : ℝ≥0, LipschitzWith k (η • A)) ∧
    (∀ r, HasDerivAt (η • A) (weightedFormRate η A r) r) ∧
    (∀ r v z, (η • A) r v z = (η • A) r z v) := by
  have hcomp : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (fun _ h => Ioo_subset_Icc_self (hs h))
  have hc : HasCompactSupport (η • A) := hcomp.mono' (support_smul_subset_left η A |>.trans (subset_tsupport η))
  refine ⟨hc.exists_bound_of_continuous (dη.smul dA).continuous,
    ContDiff.lipschitzWith_of_hasCompactSupport hc (dη.smul dA) (by norm_num),fun r => ((contDiff_one_iff_deriv.mp dη).1 r).hasDerivAt.smul
    (((contDiff_one_iff_deriv.mp dA).1 r).hasDerivAt),?_⟩
  intro r v z
  change η r * A r v z = η r * A r z v
  by_cases h : r ∈ tsupport η
  · rw [sym r (Ioo_subset_Icc_self (hs h))]
  · rw [notMem_support.mp (fun hv => h (subset_tsupport _ hv)),zero_mul,zero_mul]

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem cutoff_memLp_pair {s t : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → F}
    (hx : MemLp x 2 (slab s t)) (c : ℝ → ℝ) (dc : ContDiff ℝ 1 c) (tc : tsupport c ⊆ Ioo s t) :
    MemLp (fun r => c r • x r) 2 (volume : Measure ℝ) ∧
      MemLp (fun r => deriv c r • x r) 2 (volume : Measure ℝ) :=
  ⟨slab_cutoff_memLp c dc.continuous (fun r hr => (cutoff_and_deriv_zero tc r hr).1) hx,
    slab_cutoff_memLp (deriv c) (contDiff_one_iff_deriv.mp dc).2
      (fun r hr => (cutoff_and_deriv_zero tc r hr).2) hx⟩

/-- Exact compact-time identity for the *actual finite slab variational solution*.
In particular, none of the shifted tests are assumed smooth in the energy space. -/
theorem energySolution_weighted_duality {J : K →L[ℝ] H} {s t : ℝ} (hst : s ≤ t)
    {G : PrincipalForms J s t} {u₀ : K} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 K s t}
    (hs : IsEnergySolution G u₀ w₀ f u w) (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η)
    (tη : tsupport η ⊆ Ioo s t) :
    (∫ r, weightedFormRate η G.mass r (w r) (w r)) -
        (∫ r, weightedFormRate η G.stiffness r (u r) (u r)) =
      2 * ∫ r, inner ℝ
        (deriv η r • (InnerProductSpace.toDual ℝ H).symm (G.mass r (w r)) + η r • f r) (w r) := by
  obtain ⟨χ,dχ,tχ,χone⟩ := exists_slab_inner_cutoff η tη
  let B (r : ℝ) := (InnerProductSpace.toDual ℝ H).symm (G.mass r (w r))
  let D (r : ℝ) := momentumRateAt J (G.stiffness r) (u r) (f r)
  let U (r : ℝ) := χ r • u r
  let W (r : ℝ) := deriv χ r • J (u r) + χ r • w r
  let P (r : ℝ) := η r • B r
  let Q (r : ℝ) := deriv η r • B r + η r • f r
  let R (r : ℝ) := deriv η r • J.adjoint (B r) + η r • D r
  have bm : MemLp B 2 (slab s t) :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (slab_eval_memLp G.mass G.mass_c1.continuous (Lp.memLp w))
  have dm : MemLp D 2 (slab s t) :=
    (J.adjoint.comp_memLp f).sub ((InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (slab_eval_memLp G.stiffness G.stiffness_c1.continuous (Lp.memLp u)))
  have um : MemLp U 2 (volume : Measure ℝ) := (cutoff_memLp_pair (Lp.memLp u) χ dχ tχ).1
  have wm : MemLp W 2 (volume : Measure ℝ) :=
    (cutoff_memLp_pair (J.comp_memLp u) χ dχ tχ).2.add (cutoff_memLp_pair (Lp.memLp w) χ dχ tχ).1
  have pm : MemLp P 2 (volume : Measure ℝ) := (cutoff_memLp_pair bm η dη tη).1
  have qm : MemLp Q 2 (volume : Measure ℝ) :=
    (cutoff_memLp_pair bm η dη tη).2.add (cutoff_memLp_pair (Lp.memLp f) η dη tη).1
  have rm : MemLp R 2 (volume : Measure ℝ) :=
    (cutoff_memLp_pair (J.adjoint.comp_memLp' bm) η dη tη).2.add (cutoff_memLp_pair dm η dη tη).1
  have kin := localized_pivot_increment J (u : ℝ → K) (w : ℝ → H) (J u₀)
    (Lp.memLp w) (pivot_primitive_from_solution hst hs) χ dχ (cutoff_and_deriv_zero tχ)
  have mom := localized_pivot_increment J.adjoint B D (momentumAt J (G.mass s) w₀) dm
    (momentum_primitive_from_solution hst hs) η dη (cutoff_and_deriv_zero tη)
  have bw (r : ℝ) (v : H) : inner ℝ (B r) v = G.mass r (w r) v :=
    InnerProductSpace.toDual_symm_apply
  have yes (r : ℝ) (hr : r ∈ tsupport η) : U r = u r ∧ W r = w r := by
    have hh := χone r hr
    have d0 : deriv χ r = 0 := by rw [hh.deriv_eq,deriv_const]
    simp [U,W,hh.eq_of_nhds,d0]
  have no (r : ℝ) (hr : r ∉ tsupport η) : η r = 0 ∧ deriv η r = 0 :=
    ⟨notMem_support.mp (fun h => hr (subset_tsupport _ h)),notMem_support.mp (fun h => hr (support_deriv_subset h))⟩
  have ep : ∀ r v, inner ℝ (P r) v = (η • G.mass) r (W r) v := by
    intro r v
    change inner ℝ (η r • B r) v = η r * G.mass r (W r) v
    rw [real_inner_smul_left,bw]
    by_cases h : r ∈ tsupport η
    · rw [(yes r h).2]
    · simp [(no r h).1]
  have er : ∀ r v, inner ℝ (R r) v = inner ℝ (Q r) (J v) - (η • G.stiffness) r (U r) v := by
    intro r v
    change inner ℝ (deriv η r • J.adjoint (B r) + η r • D r) v =
      inner ℝ (deriv η r • B r + η r • f r) (J v) - η r * G.stiffness r (U r) v
    simp only [inner_add_left,real_inner_smul_left,J.adjoint_inner_left,D,momentumRateAt_pair]
    by_cases h : r ∈ tsupport η
    · rw [(yes r h).1]; ring
    · simp [(no r h).1]
  obtain ⟨⟨ca,ba⟩,⟨ka,la⟩,da,sa⟩ := weightedForm_regular η G.stiffness dη G.stiffness_c1 tη G.stiffness_symmetric
  obtain ⟨⟨cm,bm'⟩,⟨km,lm⟩,dm',sm⟩ := weightedForm_regular η G.mass dη G.mass_c1 tη G.mass_symmetric
  have e := raw_wave_energy_duality J _ _ _ _ ca cm ba bm' ka km la lm
    (.of_forall da) (.of_forall dm') sa sm U R W P Q um rm wm pm qm (.of_forall ep) (.of_forall er) mom kin
  have epm (r : ℝ) : weightedFormRate η G.mass r (W r) (W r) = weightedFormRate η G.mass r (w r) (w r) := by
    by_cases h : r ∈ tsupport η
    · rw [(yes r h).2]
    · simp [weightedFormRate,(no r h).1,(no r h).2]
  have epa (r : ℝ) : weightedFormRate η G.stiffness r (U r) (U r) = weightedFormRate η G.stiffness r (u r) (u r) := by
    by_cases h : r ∈ tsupport η
    · rw [(yes r h).1]
    · simp [weightedFormRate,(no r h).1,(no r h).2]
  have epq (r : ℝ) : inner ℝ (Q r) (W r) = inner ℝ (Q r) (w r) := by
    by_cases h : r ∈ tsupport η
    · rw [(yes r h).2]
    · simp [Q,(no r h).1,(no r h).2]
  simpa only [epm,epa,epq] using e
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slab_weighted_form_integrable {s t : ℝ} (c : ℝ → ℝ) (A : ℝ → Form E)
    (hc : Continuous c) (hA : Continuous A) {x y : ℝ → E}
    (hx : MemLp x 2 (slab s t)) (hy : MemLp y 2 (slab s t)) :
    Integrable (fun r => c r * A r (x r) (y r)) (slab s t) := by
  let T (r : ℝ) : StrongDual ℝ E := (c r • A r) (x r)
  have hh : MemLp T 2 (slab s t) := slab_eval_memLp (c • A) (hc.smul hA) hx
  have hm : AEStronglyMeasurable (fun r => T r (y r)) (slab s t) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hh.aestronglyMeasurable.prodMk hy.aestronglyMeasurable)
  apply (hh.norm.integrable_mul hy.norm).mono' hm
  exact .of_forall fun r => (T r).le_opNorm (y r)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact scalar distributional energy balance of every solution to the actual weak
wave Cauchy system, without a strong-time regularity hypothesis. -/
theorem energySolution_distributional_balance {J : V →L[ℝ] H} {s t : ℝ} (hst : s ≤ t)
    {G : PrincipalForms J s t} {u₀ : V} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (hs : IsEnergySolution G u₀ w₀ f u w) (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η)
    (tη : tsupport η ⊆ Ioo s t) :
    -(∫ r, deriv η r * ((G.mass r (w r) (w r) + G.stiffness r (u r) (u r)) / 2) ∂slab s t) =
      ∫ r, η r * (inner ℝ (f r) (w r) +
        ((deriv G.stiffness r) (u r) (u r) - (deriv G.mass r) (w r) (w r)) / 2) ∂slab s t := by
  let m (r : ℝ) := deriv η r * G.mass r (w r) (w r)
  let a (r : ℝ) := deriv η r * G.stiffness r (u r) (u r)
  let md (r : ℝ) := η r * (deriv G.mass r) (w r) (w r)
  let ad (r : ℝ) := η r * (deriv G.stiffness r) (u r) (u r)
  let F (r : ℝ) := η r * inner ℝ (f r) (w r)
  have ic := (contDiff_one_iff_deriv.mp dη).2
  have im : Integrable m (slab s t) := slab_weighted_form_integrable _ G.mass ic G.mass_c1.continuous (Lp.memLp w) (Lp.memLp w)
  have ia : Integrable a (slab s t) := slab_weighted_form_integrable _ G.stiffness ic G.stiffness_c1.continuous (Lp.memLp u) (Lp.memLp u)
  have idm : Integrable md (slab s t) := slab_weighted_form_integrable η (deriv G.mass) dη.continuous (contDiff_one_iff_deriv.mp G.mass_c1).2 (Lp.memLp w) (Lp.memLp w)
  have ida : Integrable ad (slab s t) := slab_weighted_form_integrable η (deriv G.stiffness) dη.continuous (contDiff_one_iff_deriv.mp G.stiffness_c1).2 (Lp.memLp u) (Lp.memLp u)
  have iF : Integrable F (slab s t) := slab_weighted_form_integrable η (fun _ => innerSL ℝ) dη.continuous continuous_const (Lp.memLp f) (Lp.memLp w)
  have em : (∫ r, weightedFormRate η G.mass r (w r) (w r)) =
      (∫ r, md r ∂slab s t) + ∫ r, m r ∂slab s t := by
    rw [←integral_add idm im]
    have e : (fun r => weightedFormRate η G.mass r (w r) (w r)) = fun r => md r + m r := by funext r; rfl
    rw [e]
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc s t)
    intro r hr; obtain ⟨h1,h2⟩ := cutoff_and_deriv_zero tη r hr
    simp [m,md,h1,h2]
  have ea : (∫ r, weightedFormRate η G.stiffness r (u r) (u r)) =
      (∫ r, ad r ∂slab s t) + ∫ r, a r ∂slab s t := by
    rw [←integral_add ida ia]
    have e : (fun r => weightedFormRate η G.stiffness r (u r) (u r)) = fun r => ad r + a r := by funext r; rfl
    rw [e]
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc s t)
    intro r hr; obtain ⟨h1,h2⟩ := cutoff_and_deriv_zero tη r hr
    simp [a,ad,h1,h2]
  have ef : (∫ r, inner ℝ (deriv η r • (InnerProductSpace.toDual ℝ H).symm (G.mass r (w r)) + η r • f r) (w r)) =
      (∫ r, m r ∂slab s t) + ∫ r, F r ∂slab s t := by
    rw [←integral_add im iF]
    have e : (fun r => inner ℝ (deriv η r • (InnerProductSpace.toDual ℝ H).symm (G.mass r (w r)) + η r • f r) (w r)) = fun r => m r + F r := by
      funext r; simp only [m,F,inner_add_left,real_inner_smul_left,InnerProductSpace.toDual_symm_apply]
    rw [e]
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc s t)
    intro r hr; obtain ⟨h1,h2⟩ := cutoff_and_deriv_zero tη r hr
    simp [m,F,h1,h2]
  have e := energySolution_weighted_duality hst hs η dη tη
  rw [em,ea,ef] at e
  have e₁ : (fun r => deriv η r * ((G.mass r (w r) (w r) + G.stiffness r (u r) (u r)) / 2)) =
      fun r => (m r+a r) / 2 := by funext r; dsimp only [m,a]; ring
  have e₂ : (fun r => η r * (inner ℝ (f r) (w r) +
      ((deriv G.stiffness r) (u r) (u r) - (deriv G.mass r) (w r) (w r)) / 2)) =
      fun r => F r + (ad r - md r)/2 := by funext r; dsimp only [F,ad,md]; ring
  have hdi : Integrable (fun r => (ad r-md r)/2) (slab s t) := (ida.sub idm).div_const 2
  rw [e₁,e₂,integral_div,integral_add im ia,integral_add iF hdi,integral_div,integral_sub ida idm]
  linarith
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
