module

public import TruthMines.Results.WeightedFourier.Upper
public import TruthMines.Results.FourierCritical.Families

/-!
# Independent mass fractions on the dyadic annuli
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

variable {d n N : ℕ} [NeZero d] {p : ℝ} {M : ℕ → Law d} {t : ℕ → ℝ}

/-- The undiluted mass in annulus i is proportional to 2^(-ip).
Only a fraction tᵢ of this mass is retained. -/
def base (M : ℕ → Law d) (p : ℝ) (t : ℕ → ℝ) (N : ℕ) :=
  layers (fun i => diracMixture (move i (M i)).μ (t i)) p N

def shrink (x : Space d) := (6:ℝ)⁻¹ • x

omit [NeZero d] in
@[fun_prop] lemma shrink_cont : Continuous (shrink (d := d)) := by
  unfold shrink
  fun_prop

omit [NeZero d] in
@[simp] lemma shrink_zero : shrink (0 : Space d) = 0 := smul_zero _

/-- After shrinking, the weight never exceeds its value at the dyadic radius. -/
def law (M : ℕ → Law d) (p : ℝ) (t : ℕ → ℝ) (N : ℕ) := (base M p t N).map shrink

lemma base_prob (M : ℕ → Law d) (N : ℕ) (hp : 0 < p) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (base M p t N) := by
  have inst (i : ℕ) : IsProbabilityMeasure (diracMixture (move i (M i)).μ (t i)) :=
    diracMixture_prob (ht i)
  exact layers_prob _ hp N

lemma law_prob (M : ℕ → Law d) (N : ℕ) (hp : 0 < p) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (law M p t N) := by
  have := base_prob M N hp ht
  exact ⟨by rw [law,Measure.map_apply shrink_cont.measurable MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

lemma base_inside (h : Bounded M N) : Inside (base M p t N) (6 * radius N) :=
  layers_inside _ (by norm_num) (fun i hi => diracMixture_ae_norm_le (moved_inside i (h i hi))
    (mul_nonneg (by norm_num) (radius_pos' _).le))

omit [NeZero d] in
lemma shrink_le {x : Space d} (h : ‖x‖ ≤ 6 * radius n) : ‖shrink x‖ ≤ radius n := by
  rw [shrink,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith

lemma law_inside (h : Bounded M N) : Inside (law M p t N) (radius N) := by
  apply (ae_map_iff shrink_cont.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr
  exact (base_inside h).mono fun _ hx => shrink_le hx

lemma law_integral (hp : 0 < p) (ht : ∀ i, 0 ≤ t i) {f : Space d → ℝ}
    (hm : Measurable f) (hf : f 0 = 0)
    (hi : ∀ i < N, Integrable (fun x => f (shrink x)) (move i (M i)).μ) :
    (∫ x, f x ∂law M p t N) = ∑ i ∈ range N, mass p i * t i *
      ∫ x, f (shrink x) ∂(move i (M i)).μ := by
  have he (i : ℕ) (h : i < N) : Integrable (fun x => f (shrink x))
      (diracMixture (move i (M i)).μ (t i)) :=
    ((hi i h).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
  rw [law,integral_map shrink_cont.measurable.aemeasurable hm.aestronglyMeasurable,base,
    layers_integral _ hp he,shrink_zero,hf,smul_zero,add_zero]
  refine sum_congr rfl fun i h => ?_
  rw [diracMixture_integral (hi i (mem_range.mp h)) (ht i)]
  simp only [shrink_zero,hf,mul_zero,add_zero,smul_eq_mul,mul_assoc]

end TruthMines.WeightedFourier
