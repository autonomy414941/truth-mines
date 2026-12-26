module

public import TruthMines.Results.WilsonSlabOverlap.Marginals

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter Set
open scoped ENNReal

variable {n : ℕ} [NeZero n]

def slabLaw (b : ℝ) (U : Field n) : Measure (Field n) :=
  (dg n).withDensity fun W => ENNReal.ofReal (conditionalWeight b U W)

theorem continuous_conditional (b : ℝ) :
    Continuous (fun p : Pair n => conditionalWeight b p.1 p.2) :=
  ((continuous_boltzmannWeight b).comp continuous_secondField).div
    ((continuous_fiberMass b).comp continuous_fst) fun p => (fiberMass_pos b p.1).ne'

theorem conditional_pos (b : ℝ) (U W : Field n) : 0 < conditionalWeight b U W :=
  div_pos (boltzmannWeight_pos _ _) (fiberMass_pos b U)

theorem slab_integral (b : ℝ) (U : Field n) (f : Field n → ℝ) :
    ∫ W, f W ∂slabLaw b U = slabMean b U f := by
  have h : Continuous (fun W => conditionalWeight b U W) :=
    (continuous_conditional (n:=n) b).comp (f:=fun W : Field n => (U,W))
        (continuous_const.prodMk continuous_id)
  have hm : AEMeasurable (fun W => ENNReal.ofReal (conditionalWeight b U W)) (dg n) :=
    (ENNReal.continuous_ofReal.comp h).aemeasurable
  rw [slabLaw, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (conditional_pos _ _ _).le, smul_eq_mul]
  rfl

instance slabLaw_prob (b : ℝ) (U : Field n) : IsProbabilityMeasure (slabLaw b U) := by
  have h : IsFiniteMeasure (slabLaw b U) := by
    have hc : Continuous (fun W => conditionalWeight b U W) :=
      (continuous_conditional (n:=n) b).comp (f:=fun W : Field n => (U,W))
        (continuous_const.prodMk continuous_id)
    exact isFiniteMeasure_withDensity_ofReal (compactInt hc).hasFiniteIntegral
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
  have h1 := slab_integral b U (fun _ => 1)
  simpa [slabMean, Measure.real, dg, normalize_conditional] using h1

theorem continuous_mean (b : ℝ) {f : Field n → ℝ} (hf : Continuous f) :
    Continuous (fun U => slabMean b U f) := by
  have h : Continuous (Function.uncurry (fun U W : Field n =>
      conditionalWeight b U W * f W)) := (continuous_conditional b).mul (hf.comp continuous_snd)
  have hc := continuous_parametric_integral_of_continuous (μ:=dg n) h isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

theorem mean_refresh (b : ℝ) (U V : Field n) (f : Field n → ℝ) :
    slabMean b (refresh U V) f = slabMean b U f := by
  have h (W : Field n) : refresh (refresh U V) W = refresh U W := by
    funext e
    simp [refresh]
    split_ifs <;> rfl
  simp [slabMean, conditionalWeight, h]

theorem integral_refresh (b : ℝ) {f : Field n → ℝ} (hf : Continuous f) :
    ∫ U, (∫ W, conditionalWeight b U W * f (refresh U W) ∂dg n)
        ∂wilsonMeasure 2 (box n) b = ∫ U, f U ∂wilsonMeasure 2 (box n) b := by
  refine (integrate_pair b (fun p => f (secondField p))
    (compactInt ((replicaDensity_continuous b).mul (hf.comp continuous_secondField)))).symm.trans ?_
  exact (integral_map continuous_secondField.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [(second_law n b).map_eq])

/-- Inserting two copies of a slab observable gives the square of its conditional mean. -/
theorem replica_square (b : ℝ) {f : Field n → ℝ} (hf : Continuous f)
    (h : ∀ U W, f (refresh U W) = f W) :
    ∫ p, f p.1 * f (secondField p) ∂replicaLaw n b =
      ∫ U, slabMean b U f ^ 2 ∂wilsonMeasure 2 (box n) b := by
  rw [integrate_pair b (fun p => f p.1 * f (secondField p)) (compactInt ((replicaDensity_continuous b).mul
    ((hf.comp continuous_fst).mul (hf.comp continuous_secondField))))]
  have hh := integral_refresh b (f:=fun U => f U * slabMean b U f) (hf.mul (continuous_mean b hf))
  simp only [secondField, h, mean_refresh] at hh ⊢
  calc
    _ = ∫ U, f U * slabMean b U f ∂wilsonMeasure 2 (box n) b := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only [slabMean]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun W => by dsimp only; ring)
    _ = _ := by
      rw [← hh]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      simp_rw [← mul_assoc, integral_mul_const, sq]
      rfl

end TruthMines.Results.WilsonSlabOverlap
