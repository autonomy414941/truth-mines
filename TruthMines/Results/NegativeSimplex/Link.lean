module

public import TruthMines.Results.NegativeSimplex.Kernel
public import TruthMines.Results.NegativeSimplex.Moments

/-!
# Lifting Gaussian noise to an arbitrary probability space
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → E} {t : ℝ}

theorem expect_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : MeasurePreserving g μ ν)
    {f : β → ℝ} (hf : Measurable f) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hg.map_eq, integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]

def link (P : Measure Ω) (X : Ω → E) (t : ℝ) :=
  (P.prod P).withDensity fun z => ENNReal.ofReal (kernel t (X z.1) (X z.2))

variable (ht : t^2 < 1) (hX : MeasurePreserving X P (stdGaussian E))
include ht hX

omit [IsProbabilityMeasure P] in
private theorem row_one (x : E) :
    (∫⁻ v, ENNReal.ofReal (kernel t x (X v)) ∂P) = 1 := by
  rw [hX.lintegral_comp (kernel_measurable t x).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal ((kernel_lp ht x).integrable (by norm_num))
      (ae_of_all _ fun y => (kernel_pos ht x y).le), kernel_mean ht, ENNReal.ofReal_one]

omit ht [IsProbabilityMeasure P] in
private theorem link_measurable (t : ℝ) :
    Measurable (fun z : Ω × Ω => ENNReal.ofReal (kernel t (X z.1) (X z.2))) := by
  have := hX.measurable
  unfold kernel energy
  fun_prop

theorem link_fst : MeasurePreserving Prod.fst (link P X t) P := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  have h : MeasurableSet ((Prod.fst : Ω × Ω → Ω) ⁻¹' s) := measurable_fst hs
  rw [Measure.map_apply measurable_fst hs, link, withDensity_apply _ h,
    ← lintegral_indicator h, lintegral_prod _ (((link_measurable hX t).indicator h).aemeasurable)]
  have he (x : Ω) :
      (∫⁻ y, (Prod.fst ⁻¹' s).indicator
        (fun z : Ω × Ω => ENNReal.ofReal (kernel t (X z.1) (X z.2))) (x,y) ∂P) =
        s.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx, row_one ht hX]
    · simp [Set.indicator, hx]
  simp_rw [he]
  rw [lintegral_indicator hs, setLIntegral_one]

theorem link_snd : MeasurePreserving Prod.snd (link P X t) P := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  have h : MeasurableSet ((Prod.snd : Ω × Ω → Ω) ⁻¹' s) := measurable_snd hs
  rw [Measure.map_apply measurable_snd hs, link, withDensity_apply _ h,
    ← lintegral_indicator h, lintegral_prod_symm _ (((link_measurable hX t).indicator h).aemeasurable)]
  have he (x : Ω) :
      (∫⁻ y, (Prod.snd ⁻¹' s).indicator
        (fun z : Ω × Ω => ENNReal.ofReal (kernel t (X z.1) (X z.2))) (y,x) ∂P) =
        s.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx, kernel_symm t _ (X x), row_one ht hX]
    · simp [Set.indicator, hx]
  simp_rw [he]
  rw [lintegral_indicator hs, setLIntegral_one]

theorem link_prob : IsProbabilityMeasure (link P X t) := by
  constructor
  simpa using (link_fst ht hX).measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet

omit [IsProbabilityMeasure P] in
theorem link_integral (g : Ω × Ω → ℝ) :
    (∫ z, g z ∂link P X t) =
      ∫ z : Ω × Ω, kernel t (X z.1) (X z.2) * g z ∂P.prod P := by
  rw [link, integral_withDensity_eq_integral_toReal_smul (link_measurable hX t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (kernel_pos ht _ _).le, smul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem link_integrable {g : Ω × Ω → ℝ} (hg : Integrable g (link P X t)) :
    Integrable (fun z : Ω × Ω => kernel t (X z.1) (X z.2) * g z) (P.prod P) := by
  rw [link, integrable_withDensity_iff (link_measurable hX t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg
  simpa only [ENNReal.toReal_ofReal (kernel_pos ht _ _).le, mul_comm] using hg

theorem link_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun z => f z.1 * g z.2) (link P X t) :=
  (hf.comp_measurePreserving (link_fst ht hX)).integrable_mul
    (hg.comp_measurePreserving (link_snd ht hX))

theorem link_pair {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ z, f z.1 * g z.2 ∂link P X t) =
      ∫ x, f x * (∫ y, kernel t (X x) (X y) * g y ∂P) ∂P := by
  rw [link_integral ht hX, integral_prod _ (link_integrable ht hX (link_mul ht hX hf hg))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  simp only [mul_left_comm]

theorem link_symm {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ z, f z.1 * g z.2 ∂link P X t) = ∫ z, g z.1 * f z.2 ∂link P X t := by
  rw [link_integral ht hX, link_integral ht hX, integral_prod _
    (link_integrable ht hX (link_mul ht hX hf hg)), integral_prod_symm _
    (link_integrable ht hX (link_mul ht hX hg hf))]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [kernel_symm, mul_comm (f x)]

theorem link_function {f g : E → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (mf : Measurable f) (mg : Measurable g) :
    (∫ z, f (X z.1) * g (X z.2) ∂link P X t) = cross (-t) f g := by
  have hr : (-t)^2 ≤ 1 := by rw [neg_sq]; exact ht.le
  have hi := (hf.comp_measurePreserving (measurePreserving_fst (ν := γ))).integrable_mul
    (hg.comp_measurePreserving (second_preserving hr))
  rw [link_pair ht hX (f := fun x => f (X x)) (g := fun y => g (X y)) (hf.comp_measurePreserving hX) (hg.comp_measurePreserving hX), cross,
    integral_prod _ (show Integrable (fun z : E × E => f z.1 * g (second (-t) z)) _ from hi)]
  have hw (x : E) :
      (∫ y, kernel t x (X y) * g (X y) ∂P) =
        ∫ z, g (second (-t) (x,z)) ∂γ :=
    (expect_map hX ((kernel_measurable t x).mul mg)).trans (kernel_integral ht x mg)
  simp_rw [hw, integral_const_mul]
  have hh : Measurable (fun x => ∫ z, g (second (-t) (x,z)) ∂γ) :=
    ((mg.comp (show Measurable (second (E := E) (-t)) by unfold second; fun_prop)).stronglyMeasurable.integral_prod_right').measurable
  exact expect_map hX (mf.mul hh)

theorem link_linear {f : Ω → ℝ} (hf : MemLp f 2 P) (a : E) :
    (∫ z, f z.1 * ⟪a,X z.2⟫ ∂link P X t) = -t * ∫ z, f z * ⟪a,X z⟫ ∂P := by
  have hg := (projection_lp a (p := 2) (by norm_num)).comp_measurePreserving hX
  rw [link_pair ht hX (g := fun y => ⟪a,X y⟫) hf hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hw := expect_map hX ((kernel_measurable t (X x)).mul
    (show Measurable (fun y => ⟪a,y⟫) by fun_prop))
  simp only [Pi.mul_apply] at hw ⊢
  rw [hw, kernel_integral ht _ (by fun_prop)]
  simp only [second, inner_add_right, real_inner_smul_right]
  rw [integral_add (integrable_const _) ((projection_int a).const_mul _),
    integral_const_mul (√(1 - (-t)^2)), projection_mean]
  simp
  ring
