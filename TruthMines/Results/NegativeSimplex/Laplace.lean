module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gaussian translates and a dense system in real L²
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem laplace_ext {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : ∀ u : E, Integrable (fun x => exp ⟪x,u⟫) μ)
    (h : ∀ u : E, (∫ x, exp ⟪x,u⟫ ∂μ) = ∫ x, exp ⟪x,u⟫ ∂ν) : μ = ν := by
  have he := h 0
  simp only [inner_zero_right, exp_zero, integral_const, smul_eq_mul, mul_one, measureReal_def] at he
  have hz : μ = 0 ↔ ν = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp he]
  apply Measure.ext_of_charFun
  funext u
  have hm : mgf (fun x => ⟪x,u⟫) μ = mgf (fun x => ⟪x,u⟫) ν := by
    funext t
    simpa only [mgf, real_inner_smul_right] using h (t • u)
  have hall : integrableExpSet (fun x => ⟪x,u⟫) μ = univ := by
    refine eq_univ_of_forall fun t => ?_
    simpa only [integrableExpSet, mem_ofPred_eq, real_inner_smul_right] using hi (t • u)
  have heq := eqOn_complexMGF_of_mgf' hm hz (x := Complex.I) (by simp [hall])
  simpa only [charFun_apply, complexMGF, mul_comm Complex.I] using heq

theorem std_laplace (u : E) : (∫ x, exp ⟪x,u⟫ ∂γ) = exp (‖u‖^2 / 2) := by
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  have he : HasLaw L (gaussianReal 0 (‖L‖^2).toNNReal) γ := by
    refine ⟨by fun_prop, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hw (x : E) : L x = ⟪x,u⟫ := real_inner_comm _ _
  have hn : ‖L‖ = ‖u‖ := (InnerProductSpace.toDual ℝ E).norm_map _
  simpa only [mgf, hw, one_mul, hn, Real.coe_toNNReal _ (sq_nonneg _), zero_mul,
    zero_add, one_pow, mul_one] using mgf_gaussianReal he 1

theorem laplace_int (u : E) : Integrable (fun x => exp ⟪x,u⟫) γ := by
  by_contra hn
  exact (exp_ne_zero _ ((std_laplace u).symm.trans (integral_undef hn)))

theorem laplace_lp (u : E) : MemLp (fun x => exp ⟪x,u⟫) 2 γ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [real_inner_smul_right, two_mul, exp_add, sq] using laplace_int ((2 : ℝ) • u)

def wick (u x : E) := exp (-‖u‖^2/2) * exp ⟪x,u⟫

theorem wick_lp (u : E) : MemLp (wick u) 2 γ := (laplace_lp u).const_mul _

theorem wick_int (u : E) : Integrable (wick u) γ := (wick_lp u).integrable (by norm_num)

theorem wick_mean (u : E) : (∫ x, wick u x ∂γ) = 1 := by
  unfold wick
  rw [integral_const_mul, std_laplace, ← exp_add, neg_div, neg_add_cancel, exp_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wick_pos (u x : E) : 0 < wick u x := by unfold wick; positivity

theorem wick_product (u v : E) : (∫ x, wick u x * wick v x ∂γ) = exp ⟪u,v⟫ := by
  have he (x : E) : wick u x * wick v x =
      exp (-‖u‖^2/2 + -‖v‖^2/2) * exp ⟪x,u+v⟫ := by
    unfold wick
    rw [inner_add_right, exp_add, exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, std_laplace, ← exp_add, norm_add_sq_real]
  congr 1
  ring

def weight (h : E → ℝ) : Measure E := (γ).withDensity fun x => ENNReal.ofReal (h x)

omit [BorelSpace E] in
theorem weight_finite {h : E → ℝ} (hi : Integrable h γ) : IsFiniteMeasure (weight h) := by
  constructor
  rw [weight, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2

omit [BorelSpace E] in
theorem weight_integral {h : E → ℝ} (hm : Measurable h) (hp : ∀ x, 0 ≤ h x) (g : E → ℝ) :
    (∫ x, g x ∂weight h) = ∫ x, h x * g x ∂γ := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem weight_laplace {h : E → ℝ} (hm : Measurable h) (hp : ∀ x, 0 ≤ h x)
    (hi : MemLp h 2 γ) (u : E) : Integrable (fun x => exp ⟪x,u⟫) (weight h) := by
  rw [weight, integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _)]
  exact (laplace_lp u).integrable_mul hi

theorem wick_translate (u : E) (g : E → ℝ) (hg : Measurable g) :
    (∫ x, wick u x * g x ∂γ) = ∫ x, g (x+u) ∂γ := by
  have hm : Measurable (wick u) := by unfold wick; fun_prop
  have hp := fun x => (wick_pos u x).le
  have := weight_finite (wick_int u)
  have he : weight (wick u) = (γ).map (fun x => x+u) := by
    apply laplace_ext (weight_laplace hm hp (wick_lp u))
    intro v
    rw [weight_integral hm hp, integral_map (by fun_prop) (by fun_prop)]
    have hh (x : E) : wick u x * exp ⟪x,v⟫ =
        exp (-‖u‖^2/2) * exp ⟪x,u+v⟫ := by
      rw [wick, inner_add_right, exp_add, mul_assoc]
    simp_rw [hh, inner_add_left, exp_add]
    rw [integral_const_mul, std_laplace, integral_mul_const, std_laplace, ← exp_add,
      ← exp_add, norm_add_sq_real]
    congr 1
    ring
  rw [← weight_integral hm hp, he, integral_map (by fun_prop) hg.aestronglyMeasurable]

abbrev Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] := Lp ℝ 2 (stdGaussian E)

def coherent (u : E) : Space E := (wick_lp u).toLp _

theorem coherent_ae (u : E) : (coherent u : E → ℝ) =ᵐ[γ] wick u :=
  (wick_lp u).coeFn_toLp

private theorem wick_separates (f : Space E) (ho : ∀ u, ⟪coherent u,f⟫ = 0) : f = 0 := by
  let a := fun x => max (f x) 0
  let b := fun x => max (-f x) 0
  have ha : Measurable a := (Lp.stronglyMeasurable f).measurable.max measurable_const
  have hb : Measurable b := (Lp.stronglyMeasurable f).measurable.neg.max measurable_const
  have hpa : ∀ x, 0 ≤ a x := fun x => le_max_right _ _
  have hpb : ∀ x, 0 ≤ b x := fun x => le_max_right _ _
  have hia : MemLp a 2 γ := (Lp.memLp f).mono ha.aestronglyMeasurable (ae_of_all _ fun x => by
    simp [a, abs_of_nonneg (hpa x), le_abs_self])
  have hib : MemLp b 2 γ := (Lp.memLp f).mono hb.aestronglyMeasurable (ae_of_all _ fun x => by
    simp [b, abs_of_nonneg (hpb x), neg_le_abs])
  have := weight_finite (hia.integrable (by norm_num))
  have := weight_finite (hib.integrable (by norm_num))
  have hw : weight a = weight b := by
    apply laplace_ext (weight_laplace ha hpa hia)
    intro u
    rw [weight_integral ha hpa, weight_integral hb hpb, ← sub_eq_zero,
      ← integral_sub (f := fun x => a x * exp ⟪x,u⟫) (g := fun x => b x * exp ⟪x,u⟫)
        (hia.integrable_mul (laplace_lp u)) (hib.integrable_mul (laplace_lp u))]
    apply (mul_eq_zero.mp (show exp (-‖u‖^2/2) * _ = 0 from ?_)).resolve_left (exp_ne_zero _)
    rw [← integral_const_mul, ← ho u, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coherent_ae u] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, wick]
    have he : a x - b x = f x := by unfold a b; grind
    rw [← sub_mul, he]
    ring
  have he := (withDensity_eq_iff_of_sigmaFinite ha.ennreal_ofReal.aemeasurable
    hb.ennreal_ofReal.aemeasurable (μ := γ)).mp hw
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_zero ℝ 2 γ] with x hx hz
  have hh := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (hpa _), ENNReal.toReal_ofReal (hpb _)] at hh
  rw [hz]
  change f x = 0
  unfold a b at hh
  grind

theorem wick_dense :
    (Submodule.span ℝ (range (coherent (E := E)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro f hf
  exact (Submodule.mem_bot ..).mpr (wick_separates f fun u =>
    hf _ (Submodule.subset_span (mem_range_self u)))
