module

public import TruthMines.Results.NegativeSimplex.Link
public import TruthMines.Results.NegativeSimplex.Cells

/-!
# Conditioning on a label of positive mass
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def law (f : E → ℝ) := weight (fun x => f x / mass f)

namespace Cell

variable {f : E → ℝ} (hf : Cell f)
include hf

omit [BorelSpace E] in
theorem law_prob (hp : 0 < mass f) : IsProbabilityMeasure (law f) := by
  constructor
  rw [law, weight, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.int.div_const _)
      (ae_of_all _ fun x => div_nonneg (hf.nonneg x) hp.le),
    integral_div, ← mass, div_self hp.ne', ENNReal.ofReal_one]

omit [BorelSpace E] in
theorem law_mean (g : E → ℝ) :
    (∫ x, g x ∂law f) = (∫ x, f x * g x ∂γ) / mass f := by
  rw [law, weight_integral (hf.measurable.div_const _)
    (fun x => div_nonneg (hf.nonneg x) hf.mass_nonneg), ← integral_div]
  simp_rw [div_mul_eq_mul_div]

theorem law_center (a : E) : (∫ x, ⟪a,x⟫ ∂law f) = ⟪a,center f⟫ := by
  rw [hf.law_mean, hf.first_mean, center, real_inner_smul_right, div_eq_inv_mul]

theorem law_lp : MemLp id 2 (law f) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), law, weight,
    integrable_withDensity_iff (hf.measurable.div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hf.nonneg _) hf.mass_nonneg), ← mul_div_assoc,
    mul_comm _ (f _)]
  exact (hf.weighted (IsGaussian.memLp_two_id.norm.integrable_sq)).div_const _

/-- Two independent draws from a cell recover its normalized agreement
by evaluating the Gaussian density. -/
theorem law_pair {t : ℝ} (ht : t^2 < 1) :
    let k := fun z : E × E => kernel t z.1 z.2
    Integrable k ((law f).prod (law f)) ∧
      (∫ z, k z ∂(law f).prod (law f)) = cross (-t) f f / mass f^2 := by
  intro k
  let w (x : E) := ENNReal.ofReal (f x / mass f)
  have hw : Measurable w := (hf.measurable.div_const _).ennreal_ofReal
  have hm : Measurable (fun z : E × E => w z.1 * w z.2) :=
    (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  have hp : ∀ᵐ z ∂(γ).prod γ, w z.1 * w z.2 < ⊤ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have he (z : E × E) : k z * (w z.1 * w z.2).toReal =
      kernel t z.1 z.2 * (f z.1 * f z.2) / mass f^2 := by
    unfold w k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hf.nonneg _) hf.mass_nonneg),
      ENNReal.toReal_ofReal (div_nonneg (hf.nonneg _) hf.mass_nonneg)]
    ring
  have hi := link_integrable ht (MeasurePreserving.id γ)
    (link_mul ht (MeasurePreserving.id γ) hf.lp hf.lp)
  have hg := link_function ht (MeasurePreserving.id γ) hf.lp hf.lp hf.measurable hf.measurable
  rw [link_integral ht (MeasurePreserving.id γ)] at hg
  rw [law, weight, prod_withDensity hw hw, integrable_withDensity_iff hm hp,
    integral_withDensity_eq_integral_toReal_smul hm hp]
  simp_rw [smul_eq_mul, mul_comm _ (k _), he, integral_div]
  exact ⟨hi.div_const _, congrArg (· / mass f^2) hg⟩

end Cell
